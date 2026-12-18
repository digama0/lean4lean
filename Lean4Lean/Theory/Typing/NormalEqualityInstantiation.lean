import Lean4Lean.Theory.Typing.NormalEqualitySimultaneous

namespace Lean4Lean.VEnv
open VExpr

/-- Normally and definitionally equal arguments give normal congruence at any
substitution index. The source expression may have any requested type. -/
theorem HasType.instN_normalEq (hO : Ordered env)
    (hΓ₁ : OnCtx Γ₁ (env.IsType U)) (haa' : env.IsDefEq U Γ₀ a a' A₀)
    (W : Ctx.InstN Γ₀ a A₀ k Γ₁ Γ) (hN : NormalEq env U Γ₀ a a')
    (H : env.HasType U Γ₁ e V) :
    NormalEq env U Γ (e.inst a k) (e.inst a' k) := by
  have hΓ := (W.wf hO haa'.hasType.1 hΓ₁).2
  simpa only [instN_eq] using
    H.subst_normalEq hO hΓ (W.substEq hO hΓ₁ haa') (W.substNormalEq hO hN)

/-- Substitute normally and definitionally equal arguments into both sides of any
normal-equality derivation, at an arbitrary index. -/
theorem NormalEq.instN_both (hO : Ordered env)
    (hΓ₁ : OnCtx Γ₁ (env.IsType U)) (haa' : env.IsDefEq U Γ₀ a a' A₀)
    (W : Ctx.InstN Γ₀ a A₀ k Γ₁ Γ) (hN : NormalEq env U Γ₀ a a')
    (H : NormalEq env U Γ₁ e e') :
    NormalEq env U Γ (e.inst a k) (e'.inst a' k) := by
  have hΓ := (W.wf hO haa'.hasType.1 hΓ₁).2
  simpa only [instN_eq] using
    H.substDF hO hΓ (W.substEq hO hΓ₁ haa') (W.substNormalEq hO hN)

end Lean4Lean.VEnv
