import Lean4Lean.Theory.Typing.NormalEqualityRenaming
import Lean4Lean.Theory.Typing.NormalEqualityContext

namespace Lean4Lean.VEnv
open VExpr

/-- Both substitutions send every source variable to normally equal expressions. -/
def Ctx.SubstNormalEq (env : VEnv) (U : Nat) (Γ₀ : List VExpr) (σ τ : Subst)
    (Γ : List VExpr) : Prop :=
  ∀ {i A}, Lookup Γ i A → NormalEq env U Γ₀ (σ i) (τ i)

/-- Pointwise normal equality lifts below any target binder, irrespective of its type. -/
theorem Ctx.SubstNormalEq.lift (hN : Ctx.SubstNormalEq env U Γ₀ σ τ Γ)
    (hO : Ordered env) : Ctx.SubstNormalEq env U (B::Γ₀) σ.lift τ.lift (A::Γ) := by
  intro i C h
  cases h with
  | zero => exact .refl (.bvar Lookup.zero)
  | succ h =>
    simpa only [Subst.lift, lift] using (hN h).weakN_of_ordered hO (Ctx.LiftN.one (A := B))

/-- Convert the codomain binder of a pointwise normal-equality certificate. -/
theorem Ctx.SubstNormalEq.defeq_l (hN : Ctx.SubstNormalEq env U (B::Γ₀) σ τ Γ)
    (hO : Ordered env) (hBX : env.IsDefEq U Γ₀ B X (.sort u)) :
    Ctx.SubstNormalEq env U (X::Γ₀) σ τ Γ :=
  fun h => (hN h).defeq_l_of_ordered hO hBX

/-- Single-variable instantiation supplies pointwise normal equality below any number
of binders. The target context is the one obtained using the left argument. -/
theorem _root_.Lean4Lean.Ctx.InstN.substNormalEq (W : Ctx.InstN Γ₀ a A₀ k Γ₁ Γ)
    (hO : Ordered env) (hN : NormalEq env U Γ₀ a a') :
    Ctx.SubstNormalEq env U Γ ((Subst.one a).liftN k) ((Subst.one a').liftN k) Γ₁ := by
  induction W with
  | zero =>
    intro i B h
    cases h with
    | zero => exact hN
    | succ h => exact .refl (.bvar h)
  | succ _ ih => exact ih.lift hO

/-- Mixed single-variable instantiation supplies a typed simultaneous-substitution
certificate. Source well-formedness is required by `SubstEq` itself. -/
theorem _root_.Lean4Lean.Ctx.InstN.substEq (W : Ctx.InstN Γ₀ a A₀ k Γ₁ Γ)
    (hO : Ordered env) (hΓ₁ : OnCtx Γ₁ (env.IsType U))
    (haa' : env.IsDefEq U Γ₀ a a' A₀) :
    Ctx.SubstEq env U Γ ((Subst.one a).liftN k) ((Subst.one a').liftN k) Γ₁ := by
  induction W with
  | zero =>
    apply Ctx.SubstEq.of_lookup hΓ₁
    intro i B h
    cases h with
    | zero =>
      simpa only [Subst.liftN, lift_subst, Subst.cons_tail, subst_id,
        Subst.one, Subst.cons] using haa'
    | succ h =>
      simp only [Subst.liftN, lift_subst, Subst.cons_tail, subst_id]
      exact .bvar h
  | succ _ ih =>
    obtain ⟨hΓ₁, u, hA⟩ := hΓ₁
    simpa only [← instN_eq, Subst.liftN] using (ih hΓ₁).lift hO hA

end Lean4Lean.VEnv
