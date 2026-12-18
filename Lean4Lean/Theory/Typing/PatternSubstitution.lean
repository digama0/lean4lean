import Lean4Lean.Theory.Typing.Generation
import Lean4Lean.Theory.Typing.ParallelReduction

namespace Lean4Lean

/-- Substitute the variable images of a pattern RHS without changing its fixed terms. -/
theorem Pattern.RHS.subst_apply {p : Pattern} {m1 : List VLevel}
    {m2 : p.Path → VExpr} {σ : VExpr.Subst} (r : p.RHS) :
    (r.apply m1 m2).subst σ = r.apply m1 (fun x => (m2 x).subst σ) := by
  induction r with
  | fixed c hc => exact hc.instL.subst_eq .zero
  | var => rfl
  | app _ _ ih₁ ih₂ => simp only [Pattern.RHS.apply, VExpr.subst_app, ih₁, ih₂]

/-- A simultaneous term substitution preserves pattern matching. -/
theorem Pattern.Matches.subst {p : Pattern} {e : VExpr} {m1 : List VLevel}
    {m2 : p.Path → VExpr} {σ : VExpr.Subst} (H : p.Matches e m1 m2) :
    p.Matches (e.subst σ) m1 (fun x => (m2 x).subst σ) := by
  induction H with
  | const =>
    erw [show (fun _ : Empty => _) = _ by ext ⟨⟩]
    exact .const
  | var _ ih =>
    rw [(_ : (fun _ => _) = _)]
    exact ih.var
    ext (_|_) <;> rfl
  | app _ _ ih₁ ih₂ =>
    rw [(_ : (fun _ => _) = _)]
    exact ih₁.app ih₂
    ext (_|_) <;> rfl

/-- Every variable captured by a pattern matching a typed term has a type. Structural
application generation suffices, without a typing-uniqueness assumption. -/
theorem Pattern.Matches.hasType_of_ordered {env : VEnv} {U : Nat} {Γ : List VExpr}
    {p : Pattern} {e : VExpr} {m1 : List VLevel} {m2 : p.Path → VExpr} {V : VExpr}
    (hO : env.Ordered) (hΓ : OnCtx Γ (env.IsType U))
    (H : p.Matches e m1 m2) (he : env.HasType U Γ e V) (a) :
    ∃ A, env.HasType U Γ (m2 a) A := by
  induction H generalizing V with
  | const => cases a
  | var _ ih =>
    obtain ⟨_, _, hf, ha, _⟩ := he.app_congr_inv hO hΓ
    exact a.rec ⟨_, ha⟩ (ih hf)
  | app _ _ ih₁ ih₂ =>
    obtain ⟨_, _, hf, ha, _⟩ := he.app_congr_inv hO hΓ
    exact a.rec (ih₁ hf) (ih₂ ha)

/-- A certified simultaneous substitution preserves all checked pattern equations. -/
theorem Pattern.Check.OK.subst_of_ordered {env : VEnv} {U : Nat}
    {Γ₀ Γ : List VExpr} {σ : VExpr.Subst} (hO : env.Ordered)
    (hΓ₀ : OnCtx Γ₀ (env.IsType U)) (W : VEnv.Ctx.SubstEq env U Γ₀ σ σ Γ)
    {p : Pattern} (ck : p.Check) {m1 : List VLevel} {m2 : p.Path → VExpr}
    (H : ck.OK (env.IsDefEqU U Γ) m1 m2) :
    ck.OK (env.IsDefEqU U Γ₀) m1 (fun x => (m2 x).subst σ) := by
  refine H.map fun a b h => ?_
  simp only [← Pattern.RHS.subst_apply]
  exact VEnv.IsDefEqU.subst hO W h hΓ₀

end Lean4Lean
