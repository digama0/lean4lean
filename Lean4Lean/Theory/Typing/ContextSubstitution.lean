import Lean4Lean.Theory.Typing.Lemmas

namespace Lean4Lean.VEnv
open Lean4Lean VExpr

/-- Context conversion is an identity-substitution certificate from the original context
into the converted context. -/
theorem IsDefEqCtx.substEq (henv : Ordered env) (hΓ₀ : OnCtx Γ₀ (env.IsType U))
    (W : IsDefEqCtx env U Γ₀ Γ₁ Γ₂) :
    Ctx.SubstEq env U Γ₂ Subst.id Subst.id Γ₁ := by
  induction W with
  | zero => exact Ctx.SubstEq.id henv hΓ₀
  | succ W hA ih =>
    have hEq := hA.defeqDFC henv W
    have hId : Subst.id.lift = Subst.id := by
      funext i
      cases i <;> simp [Subst.id, Subst.lift, VExpr.lift, VExpr.liftN]
    simpa only [hId] using ih.lift_at henv hA.hasType.1 (by simpa using hEq)

end Lean4Lean.VEnv
