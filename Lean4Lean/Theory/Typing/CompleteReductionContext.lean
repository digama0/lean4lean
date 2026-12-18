import Lean4Lean.Theory.Typing.CompleteReduction

namespace Lean4Lean.VEnv

variable {env : VEnv} {U : Nat}

/-- Applicability of a root rule is preserved when its checked equations transport. -/
theorem NonNeutral.map (hctx : ∀ {e₁ e₂}, env.IsDefEqU U Γ e₁ e₂ →
    env.IsDefEqU U Γ' e₁ e₂) (H : NonNeutral env U Pat Γ e) :
    NonNeutral env U Pat Γ' e := by
  rcases H with h | ⟨p, r, m1, m2, hp, hm, hc⟩
  · exact .inl h
  · exact .inr ⟨p, r, m1, m2, hp, hm, hc.map (fun _ _ h => hctx h)⟩

private theorem equations_cons
    (hctx : ∀ Δ {e₁ e₂}, env.IsDefEqU U (Δ ++ Γ) e₁ e₂ →
      env.IsDefEqU U (Δ ++ Γ') e₁ e₂) :
    ∀ Δ {e₁ e₂}, env.IsDefEqU U (Δ ++ A::Γ) e₁ e₂ →
      env.IsDefEqU U (Δ ++ A::Γ') e₁ e₂ := by
  intro Δ e₁ e₂ h
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using
    hctx (Δ ++ [A]) (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using h)

/-- Transport complete reductions using equation transport in both directions under
any unchanged prefix. The reverse direction preserves the absence of root redexes. -/
theorem CParRed.map_ctx
    (hctx : ∀ Δ {e₁ e₂}, env.IsDefEqU U (Δ ++ Γ) e₁ e₂ →
      env.IsDefEqU U (Δ ++ Γ') e₁ e₂)
    (hctx' : ∀ Δ {e₁ e₂}, env.IsDefEqU U (Δ ++ Γ') e₁ e₂ →
      env.IsDefEqU U (Δ ++ Γ) e₁ e₂)
    (H : CParRed env U Pat Γ e e') : CParRed env U Pat Γ' e e' := by
  induction H generalizing Γ' with
  | bvar => exact .bvar
  | sort => exact .sort
  | const hn => exact .const (fun h => hn (h.map (hctx' [])))
  | app hn _ _ ih₁ ih₂ =>
    exact .app (fun h => hn (h.map (hctx' []))) (ih₁ hctx hctx') (ih₂ hctx hctx')
  | lam _ _ ih₁ ih₂ =>
    exact .lam (ih₁ hctx hctx') (ih₂ (equations_cons hctx) (equations_cons hctx'))
  | forallE _ _ ih₁ ih₂ =>
    exact .forallE (ih₁ hctx hctx') (ih₂ (equations_cons hctx) (equations_cons hctx'))
  | beta _ _ ih₁ ih₂ =>
    exact .beta (ih₁ (equations_cons hctx) (equations_cons hctx')) (ih₂ hctx hctx')
  | extra hp hm hc _ ih =>
    exact .extra hp hm (hc.map (fun _ _ h => hctx [] h)) (fun a => ih a hctx hctx')

/-- Definitionally equal contexts preserve complete reductions, without expression
or context typing hypotheses, even below an arbitrary unchanged prefix. -/
theorem CParRed.defeqDFC'_of_ordered (hO : Ordered env)
    (W : IsDefEqCtx env U Γ₀ Γ₁ Γ₂) (H : CParRed env U Pat (Δ ++ Γ₁) e e') :
    CParRed env U Pat (Δ ++ Γ₂) e e' := by
  refine H.map_ctx ?_ ?_
  · intro Ξ e₁ e₂ ⟨A, h⟩
    exact ⟨A, by simpa only [List.append_assoc] using
      IsDefEq.defeqDFC' (Δ := Ξ ++ Δ) hO W (by simpa only [List.append_assoc] using h)⟩
  · intro Ξ e₁ e₂ ⟨A, h⟩
    exact ⟨A, by simpa only [List.append_assoc] using
      IsDefEq.defeqDFC' (Δ := Ξ ++ Δ) hO (W.symm hO) (by simpa only [List.append_assoc] using h)⟩

/-- Context conversion for complete reductions. -/
theorem CParRed.defeqDFC_of_ordered (hO : Ordered env)
    (W : IsDefEqCtx env U Γ₀ Γ₁ Γ₂) (H : CParRed env U Pat Γ₁ e e') :
    CParRed env U Pat Γ₂ e e' :=
  CParRed.defeqDFC'_of_ordered (Δ := []) hO W H

end Lean4Lean.VEnv
