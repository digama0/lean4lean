import Lean4Lean.Theory.Typing.Strong

namespace Lean4Lean.VEnv

/-- A finite chain of type conversions. Each edge is a typed definitional equality
at some sort, whose universe may vary from edge to edge. -/
def TypeConvChain (env : VEnv) (U : Nat) (Γ : List VExpr) : VExpr → VExpr → Prop :=
  ReflTransGen fun A B => ∃ u, env.IsDefEq U Γ A B (.sort u)

variable {env : VEnv} {U : Nat}

/-- Reflexive type conversion needs no typing hypothesis. -/
protected theorem TypeConvChain.refl : TypeConvChain env U Γ A A := .rfl

/-- A single typed conversion is a type-conversion chain. -/
theorem IsDefEq.typeConvChain (H : env.IsDefEq U Γ A B (.sort u)) :
    TypeConvChain env U Γ A B := .tail .rfl ⟨u, H⟩

/-- Concatenate two type-conversion chains. -/
theorem TypeConvChain.trans (H₁ : TypeConvChain env U Γ A B)
    (H₂ : TypeConvChain env U Γ B C) : TypeConvChain env U Γ A C :=
  ReflTransGen.trans H₁ H₂

/-- Reverse the edges of a type-conversion chain. -/
theorem TypeConvChain.symm (H : TypeConvChain env U Γ A B) :
    TypeConvChain env U Γ B A := by
  induction H with
  | rfl => exact .rfl
  | tail _ h ih => obtain ⟨u, h⟩ := h; exact h.symm.typeConvChain.trans ih

/-- A chain acts on arbitrary typed equalities without aligning the sorts of its edges. -/
theorem TypeConvChain.convert (H : TypeConvChain env U Γ A B)
    (h : env.IsDefEq U Γ e₁ e₂ A) : env.IsDefEq U Γ e₁ e₂ B := by
  induction H with
  | rfl => exact h
  | tail _ hAB ih => obtain ⟨_, hAB⟩ := hAB; exact .defeqDF hAB ih

/-- A conversion chain transports a typing derivation to its final type. -/
theorem TypeConvChain.hasType (H : TypeConvChain env U Γ A B)
    (h : env.HasType U Γ e A) : env.HasType U Γ e B := H.convert h

/-- Typing is invariant under finite type-conversion chains. -/
theorem TypeConvChain.hasType_iff (H : TypeConvChain env U Γ A B) :
    env.HasType U Γ e A ↔ env.HasType U Γ e B :=
  ⟨H.hasType, H.symm.hasType⟩

end Lean4Lean.VEnv
