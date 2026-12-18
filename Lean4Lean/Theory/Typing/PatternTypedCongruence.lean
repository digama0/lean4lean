import Lean4Lean.Theory.Typing.Generation
import Lean4Lean.Theory.Typing.Pattern

namespace Lean4Lean.VEnv

/-- Typed equality of each substituted variable gives typed congruence of a pattern
right-hand side at its original result type, without typing coherence. -/
theorem IsDefEq.apply_pat_typed {env : VEnv} {U : Nat} (henv : Ordered env)
    {Γ : List VExpr} (hΓ : OnCtx Γ (env.IsType U))
    {p : Pattern} (r : p.RHS) {m1 : List VLevel} {m2 m2' : p.Path → VExpr}
    (ih : ∀ a A, env.HasType U Γ (m2 a) A → env.IsDefEq U Γ (m2 a) (m2' a) A)
    {V : VExpr} (H : env.HasType U Γ (r.apply m1 m2) V) :
    env.IsDefEq U Γ (r.apply m1 m2) (r.apply m1 m2') V := by
  induction r generalizing V with (simp [Pattern.RHS.apply] at H ⊢)
  | fixed c => exact H
  | app _ _ ih1 ih2 =>
    obtain ⟨_, _, hf, ha, hcongr⟩ := H.app_congr_inv henv hΓ
    exact hcongr (ih1 hf) (ih2 ha)
  | var path => exact ih path _ H

end Lean4Lean.VEnv
