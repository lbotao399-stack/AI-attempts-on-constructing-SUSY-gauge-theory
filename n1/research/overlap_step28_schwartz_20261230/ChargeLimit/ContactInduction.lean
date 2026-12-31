import ChargeLimit.ContactShear

/-! An induction that retains all lower contractions when a letter
is added on the right. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Contact
variable {N : ℕ+}
open ChargeLimit.Finite


lemma deriv_anti (p q : Component N) (A : Grassmann N) :
    Paper.deriv p (Paper.deriv q A) = -Paper.deriv q (Paper.deriv p A) := by
  induction A using grass_induction with
  | one => simp [Paper.deriv_one]
  | add x y hx hy => simp only [map_add,hx,hy,neg_add]
  | smul z x hx => simp only [map_smul,hx,smul_neg]
  | mul x r hx =>
    simp only [deriv_gen,map_sub,hx,neg_mul]
    split_ifs <;> (try simp only [map_zero]) <;> abel

lemma lower_induction {P : Grassmann N → Prop}
    (one : P 1) (add : ∀ A B, P A → P B → P (A+B))
    (smul : ∀ (z : ℂ) A, P A → P (z • A))
    (letter : ∀ A p, P A → (∀ r : Component N, P (Paper.deriv r A)) → P (A * gluino p))
    (A : Grassmann N) : P A := by
  have zero : P 0 := by simpa using smul 0 1 one
  have sub : ∀ A B, P A → P B → P (A-B) := by
    intro X Y hx hy
    simpa only [neg_one_smul,sub_eq_add_neg] using add _ _ hx (smul (-1) Y hy)
  suffices ∀ l : List (Component N), P (derivs l A) from this []
  induction A using grass_induction with
  | one =>
    rintro (_|⟨p,l⟩)
    · exact one
    change P (derivs l (Paper.deriv p 1))
    rwa [Paper.deriv_one,map_zero]
  | add x y hx hy =>
    intro l
    rw [map_add]
    exact add _ _ (hx l) (hy l)
  | smul z x hx =>
    intro l
    rw [map_smul]
    exact smul _ _ (hx l)
  | mul x p hx =>
    intro l
    induction l generalizing x with
    | nil => exact letter x p (hx []) (fun r => hx [r])
    | cons q l ih =>
      change P (derivs l (Paper.deriv q (x * gen p)))
      rw [deriv_gen,map_sub]
      apply sub
      · split_ifs
        · exact hx l
        rwa [map_zero]
      exact ih _ (fun k => hx (q::k))

end ChargeLimit.Contact
