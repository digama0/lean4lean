import Lean4Lean.Theory.Typing.DiagonalSubstitution
import Lean4Lean.Theory.Typing.PatternSubstitution
import Lean4Lean.Theory.Typing.ParallelReductionCongruence

namespace Lean4Lean
open VExpr

/-- Typed lookup images suffice to substitute through the equations of a rule check. -/
theorem Pattern.Check.OK.subst_lookup (hO : VEnv.Ordered env)
    (hσ : VEnv.Ctx.SubstTyping env U Γ₀ σ Γ) {p : Pattern} {m1 : List VLevel} {m2 : p.Path → VExpr} (ck : p.Check)
    (H : ck.OK (VEnv.IsDefEqU env U Γ) m1 m2) :
    ck.OK (VEnv.IsDefEqU env U Γ₀) m1 (fun a => (m2 a).subst σ) := by
  refine H.map fun a b h => ?_
  simp only [← Pattern.RHS.subst_apply]
  exact VEnv.IsDefEqU.subst_lookup hO hσ h

namespace VEnv
variable {env : VEnv} {U : Nat}

/-- Lift pointwise variable reductions under an arbitrary binder. -/
private theorem lift_reductions {σ τ : VExpr.Subst} (hO : Ordered env)
    (h : ∀ i, ParRed env U Pat Γ (σ i) (τ i)) :
    ∀ i, ParRed env U Pat (A::Γ) (σ.lift i) (τ.lift i) := by
  intro i
  cases i with
  | zero => exact .rfl
  | succ i => exact (h i).weakN_of_ordered hO .one

/-- Simultaneous substitution through every parallel-reduction rule. The substitution
only needs typed images of source lookups; neither context must be well formed, and
no typing, coherence, injectivity, or preservation hypothesis is imposed on the step. -/
theorem ParRed.subst (hO : Ordered env) (hσ : Ctx.SubstTyping env U Γ₀ σ Γ)
    (hστ : ∀ i, ParRed env U Pat Γ₀ (σ i) (τ i))
    (H : ParRed env U Pat Γ e e') :
    ParRed env U Pat Γ₀ (e.subst σ) (e'.subst τ) := by
  induction H generalizing Γ₀ σ τ with
  | bvar => exact hστ _
  | sort => exact .sort
  | const => exact .const
  | app _ _ ih₁ ih₂ => exact .app (ih₁ hσ hστ) (ih₂ hσ hστ)
  | lam _ _ ih₁ ih₂ =>
    exact .lam (ih₁ hσ hστ) (ih₂ (hσ.lift hO) (lift_reductions hO hστ))
  | forallE _ _ ih₁ ih₂ =>
    exact .forallE (ih₁ hσ hστ) (ih₂ (hσ.lift hO) (lift_reductions hO hστ))
  | beta _ _ ih₁ ih₂ =>
    simp only [VExpr.subst, VExpr.subst_inst]
    exact .beta (ih₁ (hσ.lift hO) (lift_reductions hO hστ)) (ih₂ hσ hστ)
  | extra hPat hMatch hCheck _ ih =>
    rw [Pattern.RHS.subst_apply]
    exact .extra hPat hMatch.subst (hCheck.subst_lookup hO hσ _) (fun a => ih a hσ hστ)

/-- A fixed substitution with typed lookup images preserves any finite sequence. -/
theorem ParRedS.subst (hO : Ordered env) (hσ : Ctx.SubstTyping env U Γ₀ σ Γ)
    (H : ParRedS env U Pat Γ e e') :
    ParRedS env U Pat Γ₀ (e.subst σ) (e'.subst σ) := by
  induction H with
  | rfl => exact .rfl
  | tail _ h ih => exact .tail ih (ParRed.subst hO hσ (fun _ => .rfl) h)

/-- A finite expression reduction and one pointwise substitution step combine. -/
theorem ParRedS.subst_step (hO : Ordered env) (hσ : Ctx.SubstTyping env U Γ₀ σ Γ)
    (hστ : ∀ i, ParRed env U Pat Γ₀ (σ i) (τ i))
    (H : ParRedS env U Pat Γ e e') :
    ParRedS env U Pat Γ₀ (e.subst σ) (e'.subst τ) :=
  .tail (ParRedS.subst hO hσ H) (ParRed.subst hO hσ hστ (.rfl : ParRed env U Pat Γ e' e'))

/-- Pointwise finite reductions of variable images induce a finite reduction of any
expression. The expression need not be typed and neither substitution needs typing. -/
theorem ParRedS.subst_congr {σ τ : VExpr.Subst} (hO : Ordered env)
    (hστ : ∀ i, ParRedS env U Pat Γ (σ i) (τ i)) (e : VExpr) :
    ParRedS env U Pat Γ (e.subst σ) (e.subst τ) := by
  induction e generalizing Γ σ τ with
  | bvar i => exact hστ i
  | sort | const => exact .rfl
  | app _ _ ih₁ ih₂ => exact .app (ih₁ hστ) (ih₂ hστ)
  | lam A _ ih₁ ih₂ =>
    refine .lam (ih₁ hστ) (ih₂ (Γ := A.subst σ :: Γ) ?_)
    intro i
    cases i with
    | zero => exact .rfl
    | succ i => exact (hστ i).weakN_of_ordered hO .one
  | forallE A _ ih₁ ih₂ =>
    refine .forallE (ih₁ hστ) (ih₂ (Γ := A.subst σ :: Γ) ?_)
    intro i
    cases i with
    | zero => exact .rfl
    | succ i => exact (hστ i).weakN_of_ordered hO .one

/-- Combine arbitrary finite body and variable-image reductions. Reduce the body at
its original substitution first, so no intermediate or target image typing is needed. -/
theorem ParRedS.subst_both (hO : Ordered env) (hσ : Ctx.SubstTyping env U Γ₀ σ Γ)
    (H : ParRedS env U Pat Γ e e')
    (hστ : ∀ i, ParRedS env U Pat Γ₀ (σ i) (τ i)) :
    ParRedS env U Pat Γ₀ (e.subst σ) (e'.subst τ) :=
  (ParRedS.subst hO hσ H).trans (ParRedS.subst_congr hO hστ e')

/-- Substitute a finite argument reduction into a finite body reduction. Only the
original argument is typed; no preservation or context well-formedness is required. -/
theorem ParRedS.inst_of_ordered (hO : Ordered env) (ha : env.HasType U Γ a A)
    (hf : ParRedS env U Pat (A::Γ) f f') (ha' : ParRedS env U Pat Γ a a') :
    ParRedS env U Pat Γ (f.inst a) (f'.inst a') := by
  refine (hf.instN hO ha .zero).trans ?_
  simp only [VExpr.inst_eq]
  refine ParRedS.subst_congr hO (σ := .one a) (τ := .one a') ?_ f'
  intro i
  cases i with
  | zero => exact ha'
  | succ i => exact .rfl

/-- A beta step followed by finite body and argument reductions. Only the original
argument must be typed; no intermediate preservation or injectivity premise is needed. -/
theorem ParRedS.beta_of_ordered (hO : Ordered env) (ha : env.HasType U Γ a A)
    (hf : ParRedS env U Pat (A::Γ) f f') (ha' : ParRedS env U Pat Γ a a') :
    ParRedS env U Pat Γ (.app (.lam A f) a) (f'.inst a') :=
  (ReflTransGen.tail .rfl (ParRed.beta .rfl .rfl)).trans
    (ParRedS.inst_of_ordered hO ha hf ha')

end VEnv
end Lean4Lean
