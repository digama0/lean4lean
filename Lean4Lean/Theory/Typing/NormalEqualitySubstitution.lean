import Lean4Lean.Theory.Typing.NormalEquality
import Lean4Lean.Theory.Typing.DiagonalSubstitution

namespace Lean4Lean.VEnv
open VExpr

/-- Lookup typing suffices to transport normal equality through diagonal simultaneous
substitution. Neither context needs to be well formed. -/
theorem NormalEq.subst_lookup (hO : Ordered env)
    (hσ : Ctx.SubstTyping env U Γ₀ σ Γ) (H : NormalEq env U Γ e₁ e₂) :
    NormalEq env U Γ₀ (e₁.subst σ) (e₂.subst σ) := by
  induction H generalizing Γ₀ σ with
  | refl h => exact .refl (h.subst_lookup hO hσ)
  | sortDF h₁ h₂ h₃ => exact .sortDF h₁ h₂ h₃
  | constDF h₁ h₂ h₃ h₄ h₅ => exact .constDF h₁ h₂ h₃ h₄ h₅
  | appDF h₁ h₂ h₃ h₄ _ _ ih₁ ih₂ =>
    exact .appDF (h₁.subst_lookup hO hσ) (h₂.subst_lookup hO hσ)
      (h₃.subst_lookup hO hσ) (h₄.subst_lookup hO hσ) (ih₁ hσ) (ih₂ hσ)
  | lamDF h₁ h₂ _ ih =>
    exact .lamDF (h₁.subst_lookup hO hσ) (h₂.subst_lookup hO hσ) (ih (hσ.lift hO))
  | forallEDF h₁ _ h₃ _ ih₁ ih₂ =>
    exact .forallEDF (h₁.subst_lookup hO hσ) (ih₁ hσ)
      (h₃.subst_lookup hO (hσ.lift hO)) (ih₂ (hσ.lift hO))
  | etaL h _ ih =>
    refine .etaL (h.subst_lookup hO hσ) ?_
    simpa only [subst, Subst.lift, lift_subst_lift] using ih (hσ.lift hO)
  | etaR h _ ih =>
    refine .etaR (h.subst_lookup hO hσ) ?_
    simpa only [subst, Subst.lift, lift_subst_lift] using ih (hσ.lift hO)
  | proofIrrel h₁ h₂ h₃ =>
    exact .proofIrrel (h₁.subst_lookup hO hσ) (h₂.subst_lookup hO hσ)
      (h₃.subst_lookup hO hσ)

/-- Single-variable substitution preserves every normal-equality rule. Only the
substituted argument's source typing is required. -/
theorem NormalEq.instN_of_ordered (hO : Ordered env) (ha : env.HasType U Γ₀ a A₀)
    (W : Ctx.InstN Γ₀ a A₀ k Γ₁ Γ) (H : NormalEq env U Γ₁ e₁ e₂) :
    NormalEq env U Γ (e₁.inst a k) (e₂.inst a k) := by
  induction H generalizing Γ k with
  | refl h => exact .refl (h.instN hO W ha)
  | sortDF h₁ h₂ h₃ => exact .sortDF h₁ h₂ h₃
  | constDF h₁ h₂ h₃ h₄ h₅ => exact .constDF h₁ h₂ h₃ h₄ h₅
  | appDF h₁ h₂ h₃ h₄ _ _ ih₁ ih₂ =>
    exact .appDF (h₁.instN hO W ha) (h₂.instN hO W ha)
      (h₃.instN hO W ha) (h₄.instN hO W ha) (ih₁ W) (ih₂ W)
  | lamDF h₁ h₂ _ ih =>
    exact .lamDF (h₁.instN hO ha W) (h₂.instN hO ha W) (ih W.succ)
  | forallEDF h₁ _ h₃ _ ih₁ ih₂ =>
    exact .forallEDF (h₁.instN hO ha W) (ih₁ W) (h₃.instN hO W.succ ha) (ih₂ W.succ)
  | etaL h _ ih =>
    refine .etaL (h.instN hO W ha) ?_
    simpa [inst, lift_instN_lo] using ih W.succ
  | etaR h _ ih =>
    refine .etaR (h.instN hO W ha) ?_
    simpa [inst, lift_instN_lo] using ih W.succ
  | proofIrrel h₁ h₂ h₃ =>
    exact .proofIrrel (h₁.instN hO W ha) (h₂.instN hO W ha) (h₃.instN hO W ha)

end Lean4Lean.VEnv
