import Lean4Lean.Theory.Typing.CompleteReduction
import Lean4Lean.Theory.Typing.PatternSubterms

namespace Lean4Lean.VEnv

/-- Every expression has a complete parallel reduct, without typing or
well-formedness assumptions on its environment or context. -/
theorem CParRed.exists_of_expr
    (env : VEnv) (U : Nat) (Pat : (p : Pattern) → p.RHS × p.Check → Prop)
    (Γ : List VExpr) (e : VExpr) : ∃ e', CParRed env U Pat Γ e e' := by
  classical
  revert Γ
  refine WellFounded.induction (r := fun a b : VExpr => sizeOf a < sizeOf b)
    (C := fun e => ∀ Γ, ∃ e', CParRed env U Pat Γ e e')
    (measure sizeOf).wf e ?_
  intro e ih Γ
  change ∀ y, sizeOf y < sizeOf e → ∀ Γ, ∃ e', CParRed env U Pat Γ y e' at ih
  have neut (hn : NonNeutral env U Pat Γ e) : ∃ e', CParRed env U Pat Γ e e' := by
    rcases hn with ⟨A, body, arg, rfl⟩ | ⟨p, r, m1, m2, hp, hm, hc⟩
    · obtain ⟨body', hb⟩ := ih body (by simp; omega) (A::Γ)
      obtain ⟨arg', ha⟩ := ih arg (by simp; omega) Γ
      exact ⟨_, .beta hb ha⟩
    · have hs (a : p.Path) := ih (m2 a) (hm.sizeOf_lt a) Γ
      exact ⟨_, .extra hp hm hc (fun a => Classical.choose_spec (hs a))⟩
  cases e with
  | bvar i => exact ⟨_, .bvar⟩
  | sort u => exact ⟨_, .sort⟩
  | const c ls =>
    by_cases hn : NonNeutral env U Pat Γ (.const c ls)
    · exact neut hn
    · exact ⟨_, .const hn⟩
  | app f a =>
    by_cases hn : NonNeutral env U Pat Γ (.app f a)
    · exact neut hn
    · obtain ⟨f', hf⟩ := ih f (by simp; omega) Γ
      obtain ⟨a', ha⟩ := ih a (by simp; omega) Γ
      exact ⟨_, .app hn hf ha⟩
  | lam A body =>
    obtain ⟨A', hA⟩ := ih A (by simp; omega) Γ
    obtain ⟨body', hb⟩ := ih body (by simp; omega) (A::Γ)
    exact ⟨_, .lam hA hb⟩
  | forallE A B =>
    obtain ⟨A', hA⟩ := ih A (by simp; omega) Γ
    obtain ⟨B', hB⟩ := ih B (by simp; omega) (A::Γ)
    exact ⟨_, .forallE hA hB⟩

end Lean4Lean.VEnv
