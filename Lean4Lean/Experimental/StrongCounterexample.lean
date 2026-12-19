import Lean4Lean.Experimental.SExpr
import Lean

/-!
Counterexample to the original experimental `IsDefEq.strong`.
Audit: `lake build Lean4Lean.Experimental.StrongCounterexample`.
The key theorem uses only standard axioms; the final one-line contradiction
inherits only the original `IsDefEq.strong` admission.

Work aided by Muse Spark and Codex.
-/

namespace Lean4Lean.SExpr.StrongCounterexample

variable [Params]

private theorem lookup_bound (h : Lookup Γ i A) : i < Γ.length := by
  induction h with
  | zero => simp
  | succ _ ih => simpa using Nat.succ_lt_succ ih

-- No context well-formedness is assumed. Every strong rule supplies the
-- additional typing premises needed to keep both terms and their type scoped.
theorem strong_scoped (h : IsDefEqStrong Γ e₁ e₂ A) :
    e₁.ClosedN Γ.length ∧ e₂.ClosedN Γ.length ∧ A.ClosedN Γ.length := by
  induction h with
  | bvar h _ ih => exact ⟨lookup_bound h, lookup_bound h, ih.1⟩
  | symm _ ih => exact ⟨ih.2.1, ih.1, ih.2.2⟩
  | trans _ _ _ ihA ih₁ ih₂ => exact ⟨ih₁.1, ih₂.2.1, ihA.1⟩
  | trans' _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₂.2.1, trivial⟩
  | sort => exact ⟨trivial, trivial, trivial⟩
  | const _ _ _ _ _ ih _ => exact ⟨trivial, trivial, ih.1⟩
  | appDF _ _ _ _ _ ihf iha ihB =>
    exact ⟨⟨ihf.1, iha.1⟩, ⟨ihf.2.1, iha.2.1⟩, ihB.1⟩
  | lamDF _ _ _ _ ihA ihB ih₁ ih₂ =>
    exact ⟨⟨ihA.1, ih₁.1⟩, ⟨ihA.2.1, ih₂.2.1⟩, ⟨ihA.1, ihB.1⟩⟩
  | forallEDF _ _ _ ihA ih₁ ih₂ =>
    exact ⟨⟨ihA.1, ih₁.1⟩, ⟨ihA.2.1, ih₂.2.1⟩, trivial⟩
  | defeqDF _ _ ihA ih => exact ⟨ih.1, ih.2.1, ihA.2.1⟩
  | beta _ _ _ _ _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₂.1, ih₁.2.2⟩
  | eta _ _ ih₁ ih₂ => exact ⟨ih₂.1, ih₁.1, ih₁.2.2⟩
  | proofIrrel _ _ _ ihp ih₁ ih₂ => exact ⟨ih₁.1, ih₂.1, ihp.1⟩
  | extra _ _ _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₂.1, ih₁.2.2⟩

-- The context has one slot, but the purported type points to a second slot.
theorem original_result_is_impossible
    (h : IsDefEqStrong [.bvar 0] (.bvar 0) (.bvar 0) (.bvar 1)) : False := by
  have impossible := (strong_scoped h).2.2
  simp [ClosedN] at impossible

theorem original_input : IsDefEq [.bvar 0] (.bvar 0) (.bvar 0) (.bvar 1) :=
  .bvar .zero

end Lean4Lean.SExpr.StrongCounterexample

#print axioms Lean4Lean.SExpr.StrongCounterexample.original_result_is_impossible
#print axioms Lean4Lean.SExpr.StrongCounterexample.original_input

namespace Lean4Lean.SExpr.StrongCounterexample

private instance emptyParameters : Params where
  env := ∅
  henv := .empty
  univs := 0
  Pat := fun _ _ => False
  classify := fun _ => none
  pat_simple := fun h => h.elim
  pat_wf := fun h => h.elim
  pat_uniq := fun h => h.elim

-- Exactly one application of our theorem to the author's unchanged theorem.
theorem actual_original_claim_contradiction : False :=
  original_result_is_impossible (Lean4Lean.SExpr.IsDefEq.strong original_input)

end Lean4Lean.SExpr.StrongCounterexample

#check @Lean4Lean.SExpr.IsDefEq.strong
#print axioms Lean4Lean.SExpr.StrongCounterexample.actual_original_claim_contradiction
#print Lean4Lean.SExpr.StrongCounterexample.actual_original_claim_contradiction

-- Inspect types, opaque proof bodies, and every inductive constructor.
open Lean in
private partial def dependencies (env : Environment) (n : Name)
    (seen : NameSet) : NameSet := Id.run do
  if seen.contains n then return seen
  let mut seen := seen.insert n
  if let some info := env.checked.get.find? n then
    if let .inductInfo v := info then
      for c in v.ctors do seen := dependencies env c seen
    let mut es := #[info.type]
    if let some v := info.value? (allowOpaque := true) then es := es.push v
    for e in es do
      for c in e.getUsedConstants do seen := dependencies env c seen
  return seen

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let key := ``Lean4Lean.SExpr.StrongCounterexample.original_result_is_impossible
  let input := ``Lean4Lean.SExpr.StrongCounterexample.original_input
  let result := ``Lean4Lean.SExpr.StrongCounterexample.actual_original_claim_contradiction
  let original := ``Lean4Lean.SExpr.IsDefEq.strong
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for root in #[key, input] do
    let deps := dependencies env root {}
    for n in deps.toArray do
      if let some info := env.checked.get.find? n then
        if let .axiomInfo _ := info then
          unless allowed.contains n do throwError "Forbidden axiom: {root}: {n}"
        if info.type.hasSorry then throwError "Sorry in dependency type: {n}"
        if let some v := info.value? (allowOpaque := true) then
          if v.hasSorry then throwError "Sorry in dependency body: {n}"
    if deps.contains original then throwError "Key/input depends on refuted theorem"
    logInfo m!"PASS full type/body/constructor closure: {root}; {deps.toArray.size} constants; no admissions or nonstandard axioms"
  let deps := dependencies env result {}
  unless deps.contains original do throwError "Final proof does not use actual original theorem"
  let mut admitted := #[]
  for n in deps.toArray do
    if let some info := env.checked.get.find? n then
      if let some v := info.value? (allowOpaque := true) then
        if v.hasSorry then admitted := admitted.push n
  unless admitted == #[original] do throwError "Unexpected final-proof admissions: {admitted}"
  logInfo m!"PASS final proof: only inherited admitted declaration is {original}"
  let mut owned := 0
  for (n, info) in env.constants.toList do
    let idx := env.getModuleIdxFor? n
    let owner := idx.map fun i => env.allImportedModuleNames[i.toNat]!
    unless idx.isNone || owner == some `Lean4Lean.Experimental.StrongCounterexample do continue
    owned := owned + 1
    if let .axiomInfo _ := info then throwError "New axiom: {n}"
    if info.type.hasSorry then throwError "New direct sorry in type: {n}"
    if let some v := info.value? (allowOpaque := true) then
      if v.hasSorry then throwError "New direct sorry in body: {n}"
  unless owned > 5 do throwError "Owned source declarations were not inspected"
  logInfo m!"PASS {owned} owned declarations including private/generated: no new direct sorry or axiom"
