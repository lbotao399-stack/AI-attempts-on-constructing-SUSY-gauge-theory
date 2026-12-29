import XuGap.Sprint04QuadraticPressure

/-!
Single comparison in the fixed bare-minor units. Keep the full quadratic
determinant, and feed the dressed covariance into the higher Wick sum.
-/
noncomputable section
open scoped InnerProduct
open Set
namespace XuGap.Sprint04
variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] {n : ℕ} (b : OrthonormalBasis (Slot n) ℂ E)
  (s : Finset (Line n)) {W C V D K L R S : Op E} {c t B d m : ℝ}

def quadraticCost (c t B d m k q : ℝ) : ℝ :=
  (columnCost c t B * m + defectCost c t B d * k) * (1 - q)⁻¹

def correctionCost (c t B d m : ℝ) (K L R S : Op E) : ℝ :=
  dressCost (columnCost c t B) ‖(1 + L) * S‖ d m 8
    (rowCost (‖R‖ * c)) (rowCost (‖(1 + K) * R‖ * c))

/-- No charged row or dressed Gram estimate is an input. -/
structure Dressing (C D K L R S : Op E) (m : ℝ) : Prop where
  neutral : Resolvent C K R
  charged : Resolvent D L S
  localChange : LocalDefect b (L - K) m
  orbitLift : ∀ i, ∃ A : Finset (Slot n), A.card = n ^ 4 ∧
    ∀ j ∈ A, ‖((R * C)†) (b j)‖ = ‖((R * C)†) (b i)‖
  orbitDressed : ∀ i, ∃ A : Finset (Slot n), A.card = n ^ 4 ∧
    ∀ j ∈ A, ‖((dressed C K R)†) (b j)‖ = ‖((dressed C K R)†) (b i)‖

variable [FiniteDimensional ℂ E]

theorem corrected_trace (H : Matched b s W C V D c t B d) (J : Dressing b C D K L R S m) :
    TraceBound (dressed D L S - dressed C K R) (correctionCost c t B d m K L R S) ∧
    Columns b ((dressed D L S)†)
      (rowCost (‖(1 + K) * R‖ * c) + correctionCost c t B d m K L R S) := by
  obtain ⟨_,_,_,ha,_,_,_⟩ := paired_comparison b s H
  obtain ⟨hc, ht, hB⟩ := H.cost
  have hc₀ := columns_left b (norm_nonneg R) (le_refl _) H.freeColumns
  have hc₁ := columns_left b (norm_nonneg ((1 + K) * R)) (le_refl _) H.freeColumns
  rw [mul_assoc (1 + K) R C] at hc₁
  have hr := rows_of_orbits b (pow_pos H.side 4) (slot_card n)
    (mul_nonneg (norm_nonneg _) hc) hc₀ J.orbitLift
  have hC := rows_of_orbits b (pow_pos H.side 4) (slot_card n)
    (mul_nonneg (norm_nonneg _) hc) hc₁ J.orbitDressed
  have hf : LocalDefect b (capped b s - plus b) 8 := by
    rw [capped, add_sub_cancel_left]
    have he := mask_defect b (detector (partners s))
    rw [detector, Finset.card_map, partners_count _ H.four, Nat.cast_ofNat] at he
    exact he
  have htr : TraceBound (dressed D L S - dressed C K R) (correctionCost c t B d m K L R S) :=
    dressed_trace b H.neutral H.charged J.neutral J.charged
      (by unfold columnCost; positivity) (norm_nonneg _) (by unfold rowCost; positivity) (by unfold rowCost; positivity)
      ha (le_refl _) hr hC H.occupied J.localChange hf
  exact ⟨htr, charged_rows b hC htr⟩

theorem log_product {x y z w : ℂ} {a b : ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0)
    (ha : |Real.log ‖x‖ - Real.log ‖y‖| ≤ a)
    (hb : |Real.log ‖z‖ - Real.log ‖w‖| ≤ b) :
    |Real.log ‖x * z‖ - Real.log ‖y * w‖| ≤ a + b := by
  rw [norm_mul, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hz),
    Real.log_mul (norm_ne_zero_iff.mpr hy) (norm_ne_zero_iff.mpr hw),
    add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add ha hb)

/-- Uniformity requires a common margin and common bounds on the genuine
normalized insertion and two-leg response, only where the denominator is nonzero. -/
theorem corrected_pressure [Fintype α]
    (H : Matched b s W C V D c t B d) (J : Dressing b C D K L R S m)
    {q j g : ℝ} (hm : ‖C * K‖ ≤ q) (hn : ‖D * L‖ ≤ q) (hq : q < 1)
    (F : MinorFamily (Slot n) α) (i₀ : Slot n)
    (h0 : minorValue b F (dressed C K R) 0 ≠ 0)
    (hresp : let T := expandMinors F i₀
             let Z := wick b T (dressed C K R) (dressed D L S)
             ∀ x ∈ Icc (0 : ℝ) 1, Z x ≠ 0 →
               ‖insertion b T (dressed C K R) (dressed D L S) x‖ ≤ j * ‖Z x‖ ∧
               ‖twoLeg b T (dressed C K R) (dressed D L S) x‖ ≤ g * ‖Z x‖) :
    let z₀ := detOp (1 + C * K) * minorValue b F (dressed C K R) 0
    let z₁ := detOp (1 + D * L) * minorValue b F (dressed D L S) 1
    z₀ ≠ 0 ∧ z₁ ≠ 0 ∧ |Real.log ‖z₁‖ - Real.log ‖z₀‖| ≤
      quadraticCost c t B d m ‖K‖ q + (j + correctionCost c t B d m K L R S * g) := by
  obtain ⟨_,_,_,ha,htr,_,_⟩ := paired_comparison b s H
  obtain ⟨hc, ht, hB⟩ := H.cost
  obtain ⟨h₀, h₁, hp⟩ := quadratic_pressure b (by unfold columnCost; positivity)
    ha htr J.localChange hm hn hq
  obtain ⟨e₀,e₁⟩ := minor_endpoints b F (dressed C K R) (dressed D L S) i₀
  obtain ⟨hnz,hz⟩ := wick_pressure b (expandMinors F i₀) _ _
    (corrected_trace b s H J).1 (e₀.symm ▸ h0) hresp
  have h1 := hnz 1 (right_mem_Icc.mpr zero_le_one)
  rw [e₁] at h1
  rw [e₀,e₁] at hz
  exact ⟨mul_ne_zero h₀ h0, mul_ne_zero h₁ h1, log_product h₁ h₀ h1 h0 hp hz⟩

end XuGap.Sprint04

#print axioms XuGap.Sprint04.corrected_trace
#print axioms XuGap.Sprint04.log_product
#print axioms XuGap.Sprint04.corrected_pressure
