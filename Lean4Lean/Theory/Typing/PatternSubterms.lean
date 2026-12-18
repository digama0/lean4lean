import Lean4Lean.Theory.Typing.Pattern

namespace Lean4Lean

/-- Every expression captured by a pattern match is smaller than the matched expression. -/
theorem Pattern.Matches.sizeOf_lt {p : Pattern} {e : VExpr} {m1 m2}
    (H : p.Matches e m1 m2) (a : p.Path) : sizeOf (m2 a) < sizeOf e := by
  induction H with
  | const => cases a
  | var _ ih =>
    cases a with
    | none => simp; omega
    | some a => have h := ih a; simp at h ⊢; omega
  | app _ _ ihf iha =>
    cases a with
    | inl a => have h := ihf a; simp at h ⊢; omega
    | inr a => have h := iha a; simp at h ⊢; omega

end Lean4Lean
