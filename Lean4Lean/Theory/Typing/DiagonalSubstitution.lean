import Lean4Lean.Theory.Typing.Lemmas

namespace Lean4Lean.VEnv
open VExpr

/-- A substitution has the types prescribed by every source-context lookup.
Unlike `SubstEq`, this predicate does not require a well-formed source context. -/
def Ctx.SubstTyping (env : VEnv) (U : Nat) (Γ₀ : List VExpr) (σ : VExpr.Subst)
    (Γ : List VExpr) : Prop :=
  ∀ {i A}, Lookup Γ i A → env.HasType U Γ₀ (σ i) (A.subst σ)

variable {env : VEnv} {U : Nat}

/-- Lift lookup typing across a binder without requiring its domain to be a type. -/
theorem Ctx.SubstTyping.lift (hσ : Ctx.SubstTyping env U Γ₀ σ Γ) (hO : Ordered env) :
    Ctx.SubstTyping env U (A.subst σ :: Γ₀) σ.lift (A::Γ) := by
  intro i B h
  cases h with
  | zero =>
    simpa only [HasType, Subst.lift, lift_subst_lift] using
      (IsDefEq.bvar (Lookup.zero (Γ := Γ₀) (ty := A.subst σ)))
  | succ h =>
    simpa only [HasType, Subst.lift, lift_subst_lift] using
      (hσ h).weak hO (B := A.subst σ)

/-- A diagonal simultaneous-substitution certificate supplies lookup typing. -/
theorem Ctx.SubstTyping.of_substEq (W : Ctx.SubstEq env U Γ₀ σ σ Γ) :
    Ctx.SubstTyping env U Γ₀ σ Γ := fun h => W.lookup h

/-- Diagonal substitution preserves typed equality using lookup typing alone.
No well-formedness assumption on either context is required. -/
theorem IsDefEq.subst_lookup (hO : Ordered env) (hσ : Ctx.SubstTyping env U Γ₀ σ Γ)
    (H : env.IsDefEq U Γ e₁ e₂ A) :
    env.IsDefEq U Γ₀ (e₁.subst σ) (e₂.subst σ) (A.subst σ) := by
  induction H generalizing Γ₀ σ with
  | bvar h => exact hσ h
  | symm _ ih => exact .symm (ih hσ)
  | trans _ _ ih₁ ih₂ => exact .trans (ih₁ hσ) (ih₂ hσ)
  | sortDF h₁ h₂ h₃ => exact .sortDF h₁ h₂ h₃
  | constDF h₁ h₂ h₃ h₄ h₅ =>
    rw [(hO.closedC h₁).instL.subst_eq .zero]
    exact .constDF h₁ h₂ h₃ h₄ h₅
  | appDF _ _ ih₁ ih₂ =>
    simpa only [subst, subst_inst] using IsDefEq.appDF (ih₁ hσ) (ih₂ hσ)
  | lamDF _ _ ih₁ ih₂ => exact .lamDF (ih₁ hσ) (ih₂ (hσ.lift hO))
  | forallEDF _ _ ih₁ ih₂ => exact .forallEDF (ih₁ hσ) (ih₂ (hσ.lift hO))
  | defeqDF _ _ ih₁ ih₂ => exact .defeqDF (ih₁ hσ) (ih₂ hσ)
  | beta _ _ ih₁ ih₂ =>
    simpa only [subst, subst_inst] using IsDefEq.beta (ih₁ (hσ.lift hO)) (ih₂ hσ)
  | eta _ ih =>
    simpa only [subst, Subst.lift, lift_subst_lift] using IsDefEq.eta (ih hσ)
  | proofIrrel _ _ _ ih₁ ih₂ ih₃ => exact .proofIrrel (ih₁ hσ) (ih₂ hσ) (ih₃ hσ)
  | extra h₁ h₂ h₃ =>
    have ⟨⟨hl, _⟩, hr, hA⟩ := hO.closed.2 h₁
    rw [hl.instL.subst_eq .zero, hr.instL.subst_eq .zero, hA.instL.subst_eq .zero]
    exact .extra h₁ h₂ h₃

/-- The same diagonal substitution transports untyped definitional equality. -/
theorem IsDefEqU.subst_lookup (hO : Ordered env) (hσ : Ctx.SubstTyping env U Γ₀ σ Γ)
    (H : env.IsDefEqU U Γ e₁ e₂) : env.IsDefEqU U Γ₀ (e₁.subst σ) (e₂.subst σ) :=
  let ⟨_, h⟩ := H; ⟨_, h.subst_lookup hO hσ⟩

end Lean4Lean.VEnv
