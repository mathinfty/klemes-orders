import Lean
import Lean.Replay

/-!
Replay the declarations in one compiled theorem file in a new environment
with only its dependencies imported. Reject local axioms and check the
complete transitive closure of references to axioms.
-/

open Lean

partial def visit (env : Environment) (n : Name) :
    StateT (NameSet × NameSet) IO Unit := do
  if (← get).1.contains n then return
  modify fun (s, a) => (s.insert n, a)
  let some ci := env.find? n | throw <| IO.userError s!"Unknown declaration {n}"
  if ci.isAxiom then
    modify fun (s, a) => (s, a.insert n)
  for dep in ci.getUsedConstantsAsSet do
    visit env dep

def main (args : List String) : IO Unit := do
  let [file] := args | throw <| IO.userError "Expected one .olean path"
  initSearchPath (← findSysroot)
  let (data, _) ← readModuleData file
  for imp in data.imports do
    unless imp.module == `Init || (`Mathlib).isPrefixOf imp.module do
      throw <| IO.userError s!"Unexpected import {imp.module}"
  let base ← importModules data.imports {} 0
  let mut map : Std.HashMap Name ConstantInfo := {}
  let mut numTheorems := 0
  for ci in data.constants do
    if ci.isAxiom then throw <| IO.userError s!"Local axiom {ci.name}"
    if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"Unreplayed constant {ci.name}"
    if map.contains ci.name || base.contains ci.name then
      throw <| IO.userError s!"Duplicate declaration {ci.name}"
    map := map.insert ci.name ci
    if let .thmInfo _ := ci then numTheorems := numTheorems + 1
  if numTheorems == 0 then throw <| IO.userError "No theorems"
  let checked ← Lean.Environment.replay map base
  let mut state : NameSet × NameSet := (∅, ∅)
  for ci in data.constants do
    unless checked.contains ci.name do throw <| IO.userError s!"Not replayed {ci.name}"
    let (_, next) ← (visit checked ci.name).run state
    state := next
  for ax in state.2 do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throw <| IO.userError s!"Unexpected transitive axiom {ax}"
  IO.println s!"Replayed declarations: {map.size}"
  IO.println s!"Theorem declarations: {numTheorems}"
  IO.println s!"Reachable declarations: {state.1.toList.length}"
  IO.println s!"Transitive axioms: {state.2.toList}"
  IO.println "PASS"
