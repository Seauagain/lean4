/-
Copyright (c) 2019 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.EnvExtension

namespace Lean

/--
Map from namespace name to (max) visibility of (any) defining module. Namespaces do not have
visibility of their own. We use this information to avoid redeclaring namespaces that would always
be provided by an import anyway.

Imported namespaces are split into `baseImported` (built once in a `HashMap` during `importBase`
or `importModules` and kept untouched on incremental delta imports so forked workers share it
read-only via CoW) and `deltaImported` (a persistent overlay for delta modules). Local namespaces
declared in the current module live in `local` and are the only entries exported by
`exportEntriesFn`.
-/
private structure State where
  baseImported   : Std.HashMap Name Environment.Visibility := {}
  deltaImported  : PHashMap Name Environment.Visibility := {}
  upgradedPublic : PHashMap Name Unit := {}
  «local»        : PHashMap Name Environment.Visibility := {}
  deriving Inhabited

private def State.find? (s : State) (n : Name) : Option Environment.Visibility :=
  (s.local.find? n).orElse fun _ =>
    if s.upgradedPublic.contains n then some .public
    else (s.deltaImported.find? n).orElse fun _ =>
      s.baseImported[n]?

private def State.contains (s : State) (n : Name) : Bool :=
  s.baseImported.contains n || s.deltaImported.contains n || s.local.contains n

/--
Environment extension for tracking all `namespace` declared by users.
-/
builtin_initialize namespacesExt : PersistentEnvExtension Name Name State ←
  registerPersistentEnvExtension {
    mkInitial       := pure {}
    addImportedFn   := fun as => do
      let env := (← read).env
      /-
      We compute a `HashMap` to improve Lean startup time.
      Note: we have used `perf` to profile Lean startup cost when processing a file containing just `import Lean`.
      6.18% of the runtime is here. It was 9.31% before the `HashMap` optimization.
      -/
      let capacity := as.foldl (init := 0) fun r e => r + e.size
      let mut map : Std.HashMap Name Environment.Visibility := Std.HashMap.emptyWithCapacity capacity
      for mod in env.header.modules, modEntries in as do
        let vis := if mod.isExported then .public else .private
        for e in modEntries do
          map := map.alter e fun
            | some .public => some .public
            | _            => some vis
      return { baseImported := map }
    addImportedDeltaFn? := some fun s deltaEntries baseModCount => do
      let env := (← read).env
      -- Insert brand-new delta namespaces into `deltaImported` (`PHashMap`) and record
      -- `.private -> .public` upgrades of base namespaces in `upgradedPublic`, keeping
      -- `baseImported` untouched (preserving read-only CoW sharing across forked workers),
      -- `baseImported` and `deltaImported` disjoint, and `local` empty so `exportEntriesFn`
      -- only exports namespaces declared in the current module.
      let mut delta := s.deltaImported
      let mut upgraded := s.upgradedPublic
      let mut modIdx := baseModCount
      for modEntries in deltaEntries do
        let vis := if env.header.modules[modIdx]!.isExported then .public else .private
        for e in modEntries do
          match s.baseImported[e]? with
          | some .public => pure ()
          | some .private =>
            if vis == .public && !upgraded.contains e then
              upgraded := upgraded.insert e ()
          | none =>
            match delta.find? e with
            | some .public => pure ()
            | some .private =>
              if vis == .public then
                delta := delta.insert e .public
            | none =>
              delta := delta.insert e vis
        modIdx := modIdx + 1
      return { s with deltaImported := delta, upgradedPublic := upgraded }
    -- local entries are not from private imports, so mark public
    addEntryFn      := fun s n => { s with «local» := s.local.insert n .public }
    exportEntriesFn s :=
      let entries := s.local.toArray.map (·.1)
      entries.qsort (·.quickLt)
    -- Namespaces from local helper constants can be disregarded in other environment branches. We
    -- do *not* want `getNamespaces` to have to wait on all prior branches.
    asyncMode       := .local
  }

namespace Environment

/-- Register a new namespace in the environment. -/
public def registerNamespace (env : Environment) (n : Name) : Environment :=
  -- Can only skip registering imported namespaces for public imports
  if namespacesExt.getState env |>.find? n |>.any (· == .public) then env else
    namespacesExt.addEntry env n

/-- Return `true` if `n` is the name of a namespace in `env`. -/
public def isNamespace (env : Environment) (n : Name) : Bool :=
  namespacesExt.getState env |>.contains n

/-- Returns an iterator over all namespaces in `env`. -/
public def getNamespaces (env : Environment) :=
  let s := namespacesExt.getState env
  ((s.baseImported.iter.append s.deltaImported.iter).append s.local.iter).map (·.1)
