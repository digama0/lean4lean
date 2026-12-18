import Lean4Lean.Theory.Typing.TypeConversion

namespace Lean4Lean.VEnv

variable {env : VEnv} {U : Nat}

/-- Transport a finite type-conversion chain along context weakening. -/
theorem TypeConvChain.weakN (H : TypeConvChain env U Γ A B) (hO : Ordered env)
    (W : Ctx.LiftN n k Γ Γ') :
    TypeConvChain env U Γ' (A.liftN n k) (B.liftN n k) := by
  induction H with
  | rfl => exact .rfl
  | tail _ h ih =>
    obtain ⟨u, h⟩ := h
    exact .tail ih ⟨u, h.weakN hO W⟩

/-- Substitute a typed term through every edge of a type-conversion chain. -/
theorem TypeConvChain.instN (H : TypeConvChain env U Γ₁ A B) (hO : Ordered env)
    (h₀ : env.HasType U Γ₀ e₀ A₀) (W : Ctx.InstN Γ₀ e₀ A₀ k Γ₁ Γ) :
    TypeConvChain env U Γ (A.inst e₀ k) (B.inst e₀ k) := by
  induction H with
  | rfl => exact .rfl
  | tail _ h ih =>
    obtain ⟨u, h⟩ := h
    exact .tail ih ⟨u, h.instN hO h₀ W⟩

/-- Instantiate universes throughout a type-conversion chain. Edge sorts may change
independently and need not be aligned. -/
theorem TypeConvChain.instL (H : TypeConvChain env U Γ A B)
    (hls : ∀ l ∈ ls, l.WF U') :
    TypeConvChain env U' (Γ.map (VExpr.instL ls)) (A.instL ls) (B.instL ls) := by
  induction H with
  | rfl => exact .rfl
  | tail _ h ih =>
    obtain ⟨u, h⟩ := h
    exact .tail ih ⟨u.inst ls, h.instL hls⟩

/-- A fixed typed domain lifts each codomain conversion, without aligning edge sorts. -/
theorem TypeConvChain.forallE_rhs (H : TypeConvChain env U (A::Γ) B B')
    (hA : env.HasType U Γ A (.sort u)) :
    TypeConvChain env U Γ (.forallE A B) (.forallE A B') := by
  induction H with
  | rfl => exact .rfl
  | tail _ h ih =>
    obtain ⟨v, h⟩ := h
    exact .tail ih ⟨.imax u v, .forallEDF hA h⟩

end Lean4Lean.VEnv
