import Lean4Lean.Theory.Typing.NormalSubstitutionCertificate
import Lean4Lean.Theory.Typing.Generation

namespace Lean4Lean.VEnv
open VExpr

variable {σ τ : VExpr.Subst}

/-- Pointwise normal equality and a typed substitution certificate give normal
congruence for any typed expression. No typing uniqueness or injectivity is assumed. -/
theorem HasType.subst_normalEq (hO : Ordered env)
    (hΓ₀ : OnCtx Γ₀ (env.IsType U)) (W : Ctx.SubstEq env U Γ₀ σ τ Γ)
    (hN : ∀ {i A}, Lookup Γ i A → NormalEq env U Γ₀ (σ i) (τ i))
    (H : env.HasType U Γ e V) :
    NormalEq env U Γ₀ (e.subst σ) (e.subst τ) := by
  induction e generalizing Γ Γ₀ σ τ V with
  | bvar i =>
    obtain ⟨_, hlookup, _⟩ := H.bvar_typeConvChain hO W.wf
    exact hN hlookup
  | sort | const => exact .refl (H.subst hO W.left hΓ₀)
  | app f a ihf iha =>
    obtain ⟨A, B, hf, ha, _⟩ := H.app_congr_inv hO W.wf
    exact .appDF (hf.subst hO W.left hΓ₀)
      (hf.substDF hO W.wf hΓ₀ W).hasType.2
      (ha.subst hO W.left hΓ₀) (ha.substDF hO W.wf hΓ₀ W).hasType.2
      (ihf hΓ₀ W hN hf) (iha hΓ₀ W hN ha)
  | lam A body ihA ihbody =>
    obtain ⟨u, B, hA, hb, _⟩ := H.lam_congr_inv hO W.wf
    have hAσ := hA.subst hO W.left hΓ₀
    exact .lamDF hAσ (hA.substDF hO W.wf hΓ₀ W)
      (ihbody ⟨hΓ₀, _, hAσ⟩ (W.lift hO hA) (Ctx.SubstNormalEq.lift hN hO) hb)
  | forallE A B ihA ihB =>
    obtain ⟨u, v, hA, hB, _⟩ := H.forallE_congr_inv hO W.wf
    have hAσ := hA.subst hO W.left hΓ₀
    exact .forallEDF hAσ (ihA hΓ₀ W hN hA)
      (hB.subst hO (W.left.lift hO hA) ⟨hΓ₀, _, hAσ⟩)
      (ihB ⟨hΓ₀, _, hAσ⟩ (W.lift hO hA) (Ctx.SubstNormalEq.lift hN hO) hB)

end Lean4Lean.VEnv
