import Lean4Lean.Theory.Typing.NormalEquality

namespace Lean4Lean.VEnv

/-- Definitionally equal contexts preserve all normal-equality rules below any
unchanged prefix. Neither context is required to be well formed. -/
theorem NormalEq.defeqDFC'_of_ordered (hO : Ordered env)
    (W : IsDefEqCtx env U Γ₀ Γ₁ Γ₂) (H : NormalEq env U (Δ ++ Γ₁) e₁ e₂) :
    NormalEq env U (Δ ++ Γ₂) e₁ e₂ := by
  generalize hΓ : Δ ++ Γ₁ = Γ at H
  induction H generalizing Δ with
  | refl h =>
    cases hΓ
    exact .refl (h.defeqDFC' hO W)
  | sortDF h₁ h₂ h₃ => exact .sortDF h₁ h₂ h₃
  | constDF h₁ h₂ h₃ h₄ h₅ => exact .constDF h₁ h₂ h₃ h₄ h₅
  | appDF hf₁ hf₂ ha₁ ha₂ _ _ ih₁ ih₂ =>
    cases hΓ
    exact .appDF (hf₁.defeqDFC' hO W) (hf₂.defeqDFC' hO W)
      (ha₁.defeqDFC' hO W) (ha₂.defeqDFC' hO W) (ih₁ rfl) (ih₂ rfl)
  | lamDF h₁ h₂ _ ih =>
    cases hΓ
    exact .lamDF (h₁.defeqDFC' hO W) (h₂.defeqDFC' hO W)
      (ih (Δ := _ :: Δ) rfl)
  | forallEDF h₁ _ h₃ _ ih₁ ih₂ =>
    cases hΓ
    exact .forallEDF (h₁.defeqDFC' hO W) (ih₁ rfl)
      (h₃.defeqDFC' (Δ := _ :: Δ) hO W) (ih₂ (Δ := _ :: Δ) rfl)
  | etaL h _ ih =>
    cases hΓ
    exact .etaL (h.defeqDFC' hO W) (ih (Δ := _ :: Δ) rfl)
  | etaR h _ ih =>
    cases hΓ
    exact .etaR (h.defeqDFC' hO W) (ih (Δ := _ :: Δ) rfl)
  | proofIrrel h₁ h₂ h₃ =>
    cases hΓ
    exact .proofIrrel (h₁.defeqDFC' hO W) (h₂.defeqDFC' hO W) (h₃.defeqDFC' hO W)

/-- Context conversion for normal equality needs no context well-formedness premise. -/
theorem NormalEq.defeqDFC_of_ordered (hO : Ordered env)
    (W : IsDefEqCtx env U Γ₀ Γ₁ Γ₂) (H : NormalEq env U Γ₁ e₁ e₂) :
    NormalEq env U Γ₂ e₁ e₂ :=
  NormalEq.defeqDFC'_of_ordered (Δ := []) hO W H

/-- Normal equality is invariant under definitionally equal contexts. -/
theorem NormalEq.defeqDFC_iff_of_ordered (hO : Ordered env)
    (W : IsDefEqCtx env U Γ₀ Γ₁ Γ₂) :
    NormalEq env U Γ₁ e₁ e₂ ↔ NormalEq env U Γ₂ e₁ e₂ :=
  ⟨NormalEq.defeqDFC_of_ordered hO W,
    NormalEq.defeqDFC_of_ordered hO (W.symm hO)⟩

/-- Convert a binder's domain without a well-formedness premise on its tail context. -/
theorem NormalEq.defeq_l_of_ordered (hO : Ordered env)
    (W : env.IsDefEq U Γ A A' (.sort u)) (H : NormalEq env U (A::Γ) e₁ e₂) :
    NormalEq env U (A'::Γ) e₁ e₂ :=
  H.defeqDFC_of_ordered hO (.succ .zero W)

end Lean4Lean.VEnv
