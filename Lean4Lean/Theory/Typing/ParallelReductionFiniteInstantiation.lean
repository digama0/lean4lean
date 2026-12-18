import Lean4Lean.Theory.Typing.ParallelReductionSimultaneous

namespace Lean4Lean.VEnv
open VExpr

variable {env : VEnv} {U : Nat}

/-- The images of a single-variable substitution follow any finite argument reduction,
including beneath the unchanged binders represented by `W`. -/
private theorem instN_images (hO : Ordered env)
    (W : Ctx.InstN Γ₀ a A₀ k Γ₁ Γ) (Harg : ParRedS env U Pat Γ₀ a a') :
    ∀ i, ParRedS env U Pat Γ ((Subst.one a).liftN k i) ((Subst.one a').liftN k i) := by
  induction W with
  | zero =>
    intro i
    cases i with
    | zero => exact Harg
    | succ i => exact .rfl
  | succ _ ih =>
    intro i
    cases i with
    | zero => exact .rfl
    | succ i => exact (ih i).weakN_of_ordered hO .one

/-- A finite argument reduction may be substituted at any index in any expression.
Neither the expression nor the argument needs typing for this congruence. -/
theorem ParRedS.instN_congr (hO : Ordered env)
    (W : Ctx.InstN Γ₀ a A₀ k Γ₁ Γ) (Harg : ParRedS env U Pat Γ₀ a a') (e : VExpr) :
    ParRedS env U Pat Γ (e.inst a k) (e.inst a' k) := by
  simp only [instN_eq]
  exact ParRedS.subst_congr hO (instN_images hO W Harg) e

/-- Combine arbitrary finite body and argument reductions at any substitution index.
Only the original argument must be typed; reducing the body first avoids assumptions
about intermediate arguments, target arguments, or context well-formedness. -/
theorem ParRedS.instN_both (hO : Ordered env)
    (Harg : ParRedS env U Pat Γ₀ a a') (ha : env.HasType U Γ₀ a A₀)
    (W : Ctx.InstN Γ₀ a A₀ k Γ₁ Γ) (H : ParRedS env U Pat Γ₁ e e') :
    ParRedS env U Pat Γ (e.inst a k) (e'.inst a' k) :=
  (H.instN hO ha W).trans (ParRedS.instN_congr hO W Harg e')

end Lean4Lean.VEnv
