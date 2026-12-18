import Lean4Lean.Theory.Typing.PatternUniverseTransport

namespace Lean4Lean.VEnv
open VExpr

/-- Parallel reduction with explicit environment and registry parameters. -/
inductive ParRed (env : VEnv) (U : Nat)
    (Pat : (p : Pattern) → p.RHS × p.Check → Prop) :
    List VExpr → VExpr → VExpr → Prop where
  | bvar : ParRed env U Pat Γ (.bvar i) (.bvar i)
  | sort : ParRed env U Pat Γ (.sort u) (.sort u)
  | const : ParRed env U Pat Γ (.const c ls) (.const c ls)
  | app : ParRed env U Pat Γ f f' → ParRed env U Pat Γ a a' →
    ParRed env U Pat Γ (.app f a) (.app f' a')
  | lam : ParRed env U Pat Γ A A' → ParRed env U Pat (A::Γ) body body' →
    ParRed env U Pat Γ (.lam A body) (.lam A' body')
  | forallE : ParRed env U Pat Γ A A' → ParRed env U Pat (A::Γ) B B' →
    ParRed env U Pat Γ (.forallE A B) (.forallE A' B')
  | beta : ParRed env U Pat (A::Γ) e₁ e₁' → ParRed env U Pat Γ e₂ e₂' →
    ParRed env U Pat Γ (.app (.lam A e₁) e₂) (e₁'.inst e₂')
  | extra : Pat p r → p.Matches e m1 m2 → r.2.OK (IsDefEqU env U Γ) m1 m2 →
    (∀ a, ParRed env U Pat Γ (m2 a) (m2' a)) →
    ParRed env U Pat Γ e (r.1.apply m1 m2')


/-- Finite sequences of parallel reduction. -/
def ParRedS (env : VEnv) (U : Nat) (Pat : (p : Pattern) → p.RHS × p.Check → Prop) (Γ : List VExpr) :=
  ReflTransGen (ParRed env U Pat Γ)

end Lean4Lean.VEnv


namespace Lean4Lean.VEnv

/-- Every expression reduces to itself, independently of declaration history and typing. -/
protected theorem ParRed.rfl : ParRed env U Pat Γ e e := by
  induction e generalizing Γ with
  | bvar => exact .bvar
  | sort => exact .sort
  | const => exact .const
  | app _ _ ih₁ ih₂ => exact .app ih₁ ih₂
  | lam _ _ ih₁ ih₂ => exact .lam ih₁ ih₂
  | forallE _ _ ih₁ ih₂ => exact .forallE ih₁ ih₂

end Lean4Lean.VEnv


namespace Lean4Lean
open VExpr

/-- Weakening preserves every equation checked by a registered pattern rule. -/
theorem Pattern.Check.OK.weakN_of_ordered (hO : VEnv.Ordered env)
    (W : Ctx.LiftN n k Γ Γ') {p : Pattern} (ck : p.Check) {m1 m2}
    (H : ck.OK (VEnv.IsDefEqU env U Γ) m1 m2) :
    ck.OK (VEnv.IsDefEqU env U Γ') m1 (fun x => (m2 x).liftN n k) := by
  refine H.map fun a b h => ?_
  simp only [← Pattern.RHS.liftN_apply]
  exact h.weakN hO W

namespace VEnv

/-- Context weakening for every parallel-reduction rule, including beta and checked
registered rule instances. No typing coherence or injectivity premise is needed. -/
theorem ParRed.weakN_of_ordered (hO : Ordered env) (W : Ctx.LiftN n k Γ Γ')
    (H : ParRed env U Pat Γ e₁ e₂) :
    ParRed env U Pat Γ' (e₁.liftN n k) (e₂.liftN n k) := by
  induction H generalizing k Γ' with
  | bvar => exact .bvar
  | sort => exact .sort
  | const => exact .const
  | app _ _ ih1 ih2 => exact .app (ih1 W) (ih2 W)
  | lam _ _ ih1 ih2 => exact .lam (ih1 W) (ih2 W.succ)
  | forallE _ _ ih1 ih2 => exact .forallE (ih1 W) (ih2 W.succ)
  | beta _ _ ih1 ih2 =>
    simp [liftN, liftN_inst_hi]
    exact .beta (ih1 W.succ) (ih2 W)
  | extra h1 h2 h3 _ ih =>
    rw [Pattern.RHS.liftN_apply]
    refine .extra h1 (Pattern.matches_liftN.2 ⟨_, h2, funext_iff.1 rfl⟩)
      (h3.weakN_of_ordered hO W _) (fun a => ih _ W)

/-- Weakening preserves any finite sequence of full parallel-reduction steps. -/
theorem ParRedS.weakN_of_ordered (hO : Ordered env) (W : Ctx.LiftN n k Γ Γ')
    (H : ParRedS env U Pat Γ e₁ e₂) :
    ParRedS env U Pat Γ' (e₁.liftN n k) (e₂.liftN n k) := by
  induction H with
  | rfl => exact .rfl
  | tail h1 h2 ih => exact .tail ih (h2.weakN_of_ordered hO W)

end VEnv
end Lean4Lean


namespace Lean4Lean
open VExpr

/-- Substitution preserves the typed equations checked by a registered pattern rule. -/
theorem Pattern.Check.OK.instN_of_ordered (hO : VEnv.Ordered env)
    (W : Ctx.InstN Γ₀ a₁ A₀ k Γ₁ Γ) (harg : VEnv.HasType env U Γ₀ a₁ A₀)
    {p : Pattern} (ck : p.Check) {m1 m2}
    (H : ck.OK (VEnv.IsDefEqU env U Γ₁) m1 m2) :
    ck.OK (VEnv.IsDefEqU env U Γ) m1 (fun x => (m2 x).inst a₁ k) := by
  refine H.map fun a b h => ?_
  simp only [← Pattern.RHS.instN_apply]
  exact h.instN hO W harg

namespace VEnv

/-- Simultaneously substitute reducing arguments into a parallel-reduction step.
Only the source argument's typing is needed to transport checked rule equations. -/
theorem ParRed.instN_of_ordered (hO : Ordered env)
    (Harg : ParRed env U Pat Γ₀ a₁ a₂) (harg : env.HasType U Γ₀ a₁ A₀)
    (W : Ctx.InstN Γ₀ a₁ A₀ k Γ₁ Γ) (H : ParRed env U Pat Γ₁ e₁ e₂) :
    ParRed env U Pat Γ (e₁.inst a₁ k) (e₂.inst a₂ k) := by
  induction H generalizing Γ k with
  | @bvar _ i =>
    dsimp [inst]
    induction W generalizing i with
    | zero =>
      cases i with simp
      | zero => exact Harg
      | succ h => exact .rfl
    | succ _ ih =>
      cases i with simp
      | zero => exact .rfl
      | succ h => exact ih.weakN_of_ordered hO .one
  | sort | const => exact .rfl
  | app _ _ ih₁ ih₂ => exact .app (ih₁ W) (ih₂ W)
  | lam _ _ ih₁ ih₂ => exact .lam (ih₁ W) (ih₂ W.succ)
  | forallE _ _ ih₁ ih₂ => exact .forallE (ih₁ W) (ih₂ W.succ)
  | beta _ _ ih₁ ih₂ =>
    simp [inst, inst0_inst_hi]
    exact .beta (ih₁ W.succ) (ih₂ W)
  | extra h₁ h₂ h₃ _ ih =>
    rw [Pattern.RHS.instN_apply]
    exact .extra h₁ (Pattern.matches_instN h₂) (h₃.instN_of_ordered hO W harg _) (fun a => ih _ W)

end VEnv
end Lean4Lean


namespace Lean4Lean.VEnv
open VExpr

variable {env : VEnv} {U : Nat}

/-- Universe instantiation preserves every core parallel-reduction rule, with the same
rule registry and environment. Only the instantiating levels need to be well formed. -/
theorem ParRed.instL (H : ParRed env U Pat Γ e₁ e₂)
    (hls : ∀ l ∈ ls, l.WF U') :
    ParRed env U' Pat (Γ.map (VExpr.instL ls)) (e₁.instL ls) (e₂.instL ls) := by
  induction H with
  | bvar => exact .bvar
  | sort => exact .sort
  | const => exact .const
  | app _ _ ih₁ ih₂ => exact .app ih₁ ih₂
  | lam _ _ ih₁ ih₂ => exact .lam ih₁ ih₂
  | forallE _ _ ih₁ ih₂ => exact .forallE ih₁ ih₂
  | beta _ _ ih₁ ih₂ =>
    simp only [instL_instN]
    exact .beta ih₁ ih₂
  | extra hPat hMatch hCheck _ ih =>
    rw [Pattern.RHS.instL_apply]
    exact .extra hPat hMatch.instL (hCheck.instL hls) ih

/-- The same universe instantiation preserves any finite sequence of core steps. -/
theorem ParRedS.instL (H : ParRedS env U Pat Γ e₁ e₂)
    (hls : ∀ l ∈ ls, l.WF U') :
    ParRedS env U' Pat (Γ.map (VExpr.instL ls)) (e₁.instL ls) (e₂.instL ls) := by
  induction H with
  | rfl => exact .rfl
  | tail _ h ih => exact .tail ih (h.instL hls)

end Lean4Lean.VEnv

namespace Lean4Lean.VEnv

variable {env : VEnv} {U : Nat}

/-- Substitute a fixed typed argument through any finite sequence of core steps.
No reduction-preservation or inversion hypothesis is required. -/
theorem ParRedS.instN (hO : Ordered env) (ha : env.HasType U Γ₀ a A₀)
    (W : Ctx.InstN Γ₀ a A₀ k Γ₁ Γ) (H : ParRedS env U Pat Γ₁ e₁ e₂) :
    ParRedS env U Pat Γ (e₁.inst a k) (e₂.inst a k) := by
  induction H with
  | rfl => exact .rfl
  | tail _ h ih => exact .tail ih (ParRed.instN_of_ordered hO .rfl ha W h)

/-- A finite body reduction and one argument step can be substituted together.
Only the source argument must be typed. -/
theorem ParRedS.instN_step (hO : Ordered env)
    (Ha : ParRed env U Pat Γ₀ a₁ a₂) (ha : env.HasType U Γ₀ a₁ A₀)
    (W : Ctx.InstN Γ₀ a₁ A₀ k Γ₁ Γ) (H : ParRedS env U Pat Γ₁ e₁ e₂) :
    ParRedS env U Pat Γ (e₁.inst a₁ k) (e₂.inst a₂ k) :=
  .tail (H.instN hO ha W) (ParRed.instN_of_ordered hO Ha ha W (.rfl : ParRed env U Pat Γ₁ e₂ e₂))

end Lean4Lean.VEnv
