import Lean4Lean.Theory.Typing.ParallelReduction

namespace Lean4Lean.VEnv
open VExpr

variable {env : VEnv} {U : Nat}

/-- Finite parallel reductions of a function and its argument combine into a finite
reduction of their application. No typing or declaration-history premise is needed. -/
theorem ParRedS.app (hf : ParRedS env U Pat Γ f f') (ha : ParRedS env U Pat Γ a a') :
    ParRedS env U Pat Γ (.app f a) (.app f' a') := by
  have harg : ParRedS env U Pat Γ (.app f a) (.app f a') := by
    induction ha with
    | rfl => exact .rfl
    | tail _ h ih => exact .tail ih (.app .rfl h)
  refine harg.trans ?_
  induction hf with
  | rfl => exact .rfl
  | tail _ h ih => exact .tail ih (.app h .rfl)

/-- Reduce the body at the original domain first, then reduce the domain while the
body stays fixed. Reflexive body steps require no typing or context conversion. -/
theorem ParRedS.lam (hA : ParRedS env U Pat Γ A A')
    (hb : ParRedS env U Pat (A::Γ) body body') :
    ParRedS env U Pat Γ (.lam A body) (.lam A' body') := by
  have hbody : ParRedS env U Pat Γ (.lam A body) (.lam A body') := by
    induction hb with
    | rfl => exact .rfl
    | tail _ h ih => exact .tail ih (.lam .rfl h)
  refine hbody.trans ?_
  induction hA with
  | rfl => exact .rfl
  | tail _ h ih => exact .tail ih (.lam h .rfl)

/-- Finite reductions of a dependent function's domain and codomain combine by
reducing the codomain first at the original domain. -/
theorem ParRedS.forallE (hA : ParRedS env U Pat Γ A A')
    (hB : ParRedS env U Pat (A::Γ) B B') :
    ParRedS env U Pat Γ (.forallE A B) (.forallE A' B') := by
  have hbody : ParRedS env U Pat Γ (.forallE A B) (.forallE A B') := by
    induction hB with
    | rfl => exact .rfl
    | tail _ h ih => exact .tail ih (.forallE .rfl h)
  refine hbody.trans ?_
  induction hA with
  | rfl => exact .rfl
  | tail _ h ih => exact .tail ih (.forallE h .rfl)

end Lean4Lean.VEnv
