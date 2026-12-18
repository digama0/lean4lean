import Lean4Lean.Theory.Typing.NormalEqualityExpressionSubstitution
import Lean4Lean.Theory.Typing.NormalSubstitutionCertificate
import Lean4Lean.Theory.Typing.NormalEqualityContext

namespace Lean4Lean.VEnv
open VExpr

/-- Mixed substitution preserves all normal-equality rules when lookup images are
both definitionally and normally equal. No semantic normal-equality theorem is used. -/
theorem NormalEq.substDF (hO : Ordered env) (hΓ₀ : OnCtx Γ₀ (env.IsType U))
    (W : Ctx.SubstEq env U Γ₀ σ τ Γ)
    (hN : ∀ {i A}, Lookup Γ i A → NormalEq env U Γ₀ (σ i) (τ i))
    (H : NormalEq env U Γ e₁ e₂) :
    NormalEq env U Γ₀ (e₁.subst σ) (e₂.subst τ) := by
  induction H generalizing Γ₀ σ τ with
  | refl h => exact h.subst_normalEq hO hΓ₀ W hN
  | sortDF h₁ h₂ h₃ => exact .sortDF h₁ h₂ h₃
  | constDF h₁ h₂ h₃ h₄ h₅ => exact .constDF h₁ h₂ h₃ h₄ h₅
  | appDF h₁ h₂ h₃ h₄ _ _ ih₁ ih₂ =>
    exact .appDF (h₁.subst hO W.left hΓ₀)
      (h₂.substDF hO W.wf hΓ₀ W).hasType.2
      (h₃.subst hO W.left hΓ₀) (h₄.substDF hO W.wf hΓ₀ W).hasType.2
      (ih₁ hΓ₀ W hN) (ih₂ hΓ₀ W hN)
  | lamDF h₁ h₂ _ ih =>
    have hA := h₁.hasType.1
    have hΓA : OnCtx (_ :: Γ₀) (env.IsType U) := ⟨hΓ₀, _, hA.subst hO W.left hΓ₀⟩
    exact .lamDF (h₁.subst hO W.left hΓ₀) (h₂.substDF hO W.wf hΓ₀ W)
      (ih hΓA (W.lift hO hA) (Ctx.SubstNormalEq.lift hN hO))
  | forallEDF h₁ _ h₃ _ ih₁ ih₂ =>
    have hA := h₁.hasType.1
    have hΓA : OnCtx (_ :: Γ₀) (env.IsType U) := ⟨hΓ₀, _, hA.subst hO W.left hΓ₀⟩
    exact .forallEDF (h₁.subst hO W.left hΓ₀) (ih₁ hΓ₀ W hN)
      (h₃.subst hO (W.lift hO hA).left hΓA)
      (ih₂ hΓA (W.lift hO hA) (Ctx.SubstNormalEq.lift hN hO))
  | etaL h _ ih =>
    obtain ⟨⟨_, hA⟩, _⟩ := (h.isType hO W.wf).forallE_inv hO
    have hΓA : OnCtx (_ :: Γ₀) (env.IsType U) := ⟨hΓ₀, _, hA.subst hO W.left hΓ₀⟩
    refine .etaL (h.substDF hO W.wf hΓ₀ W).hasType.2 ?_
    simpa only [subst, Subst.lift, lift_subst_lift] using
      ih hΓA (W.lift hO hA) (Ctx.SubstNormalEq.lift hN hO)
  | etaR h _ ih =>
    obtain ⟨⟨_, hA⟩, ⟨_, hB⟩⟩ := (h.isType hO W.wf).forallE_inv hO
    have hΓA : OnCtx (_ :: Γ₀) (env.IsType U) := ⟨hΓ₀, _, hA.subst hO W.left hΓ₀⟩
    have hAA := hA.substDF hO W.wf hΓ₀ W
    have hPi := IsDefEq.forallEDF hAA (hB.subst hO (W.lift hO hA).left hΓA)
    refine .etaR (.defeqDF hPi (h.subst hO W.left hΓ₀)) ?_
    have hb := ih hΓA (W.lift hO hA) (Ctx.SubstNormalEq.lift hN hO)
    simpa only [subst, Subst.lift, lift_subst_lift] using hb.defeq_l_of_ordered hO hAA
  | proofIrrel h₁ h₂ h₃ =>
    exact .proofIrrel (h₁.subst hO W.left hΓ₀) (h₂.subst hO W.left hΓ₀)
      (h₃.substDF hO W.wf hΓ₀ W).hasType.2

end Lean4Lean.VEnv
