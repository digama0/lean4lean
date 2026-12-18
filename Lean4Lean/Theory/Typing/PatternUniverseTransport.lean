import Lean4Lean.Theory.Typing.Pattern
import Lean4Lean.Theory.Typing.Strong

namespace Lean4Lean

/-- Instantiate universes through a pattern RHS without changing its syntax. -/
theorem Pattern.RHS.instL_apply {p : Pattern} {m1 : List VLevel}
    {m2 : p.Path → VExpr} {ls : List VLevel} (r : p.RHS) :
    (r.apply m1 m2).instL ls =
      r.apply (m1.map (VLevel.inst ls)) (fun x => (m2 x).instL ls) := by
  induction r <;> simp [RHS.apply, VExpr.instL, VExpr.instL_instL, *]

/-- Pattern matching is preserved by pointwise universe instantiation. -/
theorem Pattern.Matches.instL {p : Pattern} {e : VExpr} {m1 : List VLevel}
    {m2 : p.Path → VExpr} {ls : List VLevel} (H : p.Matches e m1 m2) :
    p.Matches (e.instL ls) (m1.map (VLevel.inst ls))
      (fun x => (m2 x).instL ls) := by
  induction H with
  | const =>
    erw [show (fun _ : Empty => _) = _ by ext ⟨⟩]
    exact .const
  | var _ ih =>
    rw [(_ : (fun _ => _) = _)]
    exact ih.var
    ext (_|_) <;> rfl
  | app _ _ ih₁ ih₂ =>
    rw [(_ : (fun _ => _) = _)]
    exact ih₁.app ih₂
    ext (_|_) <;> rfl

/-- Universe instantiation preserves every equation checked by a registered pattern. -/
theorem Pattern.Check.OK.instL {env : VEnv} {U U' : Nat}
    {Γ : List VExpr} {ls m1 : List VLevel} {p : Pattern} {ck : p.Check}
    {m2 : p.Path → VExpr}
    (H : ck.OK (VEnv.IsDefEqU env U Γ) m1 m2) (hls : ∀ l ∈ ls, l.WF U') :
    ck.OK (VEnv.IsDefEqU env U' (Γ.map (VExpr.instL ls)))
      (m1.map (VLevel.inst ls)) (fun x => (m2 x).instL ls) := by
  refine H.map fun a b h => ?_
  simp only [← Pattern.RHS.instL_apply]
  exact VEnv.IsDefEqU.instL hls h

end Lean4Lean
