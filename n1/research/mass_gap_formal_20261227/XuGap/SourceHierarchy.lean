import XuGap.SourceDegree

/-!
# The ordered finite source hierarchy

For every list length the top-degree rule defines a continuous
coefficient on the compact gauge space. Insertions are normalized
only after the common gauge integral.
-/

noncomputable section
open Matrix Equiv MeasureTheory
namespace XuGap

theorem groupedTop_empty {L P Q : Type*} [Fintype L] [IsEmpty L] [Fintype P]
    [Fintype Q] [DecidableEq Q] (e : (L ⊕ P) ≃ Q) (A : CBlock (Paired Q))
    (B : Matrix (Paired L) (Paired Q) ℂ) : groupedTop e A B = orderedPf A := by
  let d := (emptySum L P).symm.trans e
  have hw : sourceWord (groupedSlots e) A B = pairingWord A := by
    funext g
    simp only [sourceWord, linearWord, Fintype.prod_empty, one_mul, pairingWord,
      groupedSlots_inr]
    exact d.prod_comp (fun q => A (g (q,0)) (g (q,1)))
  have hc : pairFactor P = pairFactor Q := by
    rw [pairFactor, pairFactor, Fintype.card_congr d]
  rw [groupedTop, sourceTop, hw, hc, orderedPf]

variable {n k : ℕ} [NeZero n]

theorem rowCoefficient_vacuum (A : CBlock (FullSlot n)) (B : Matrix (Fin 0) (FullSlot n) ℂ) :
    rowCoefficient A B = orientedPf A := by
  have h : fitsDegree n 0 := ⟨rfl,Nat.zero_le _⟩
  haveI : IsEmpty (Fin (0 / 2)) := by rw [Nat.zero_div]; infer_instance
  rw [rowCoefficient, dif_pos h, orderedInsertion, groupedTop_empty]
  rfl

theorem rowCoefficient_change (A Y : CBlock (FullSlot n)) (B : Matrix (Fin k) (FullSlot n) ℂ) :
    rowCoefficient (Yᵀ * A * Y) (B * Y) = rowCoefficient A B * Y.det := by
  by_cases h : fitsDegree n k
  · simp only [rowCoefficient, dif_pos h]
    rw [submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_id_id,
      orderedInsertion_congruence]
  · simp only [rowCoefficient, dif_neg h, zero_mul]

theorem rowCoefficient_gauge (g : BoxSite n → GaugeSU) (U : BoxGauge n) (m : ℝ)
    (B : Matrix (Fin k) (FullSlot n) ℂ) :
    rowCoefficient (majoranaMatrix (gaugeChange g U) m) (B * (fullGauge g)ᵀ) =
      rowCoefficient (majoranaMatrix U m) B := by
  by_cases h : fitsDegree n k
  · simp only [rowCoefficient, dif_pos h]
    rw [submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_id_id,
      orderedInsertion_gauge]
  · simp only [rowCoefficient, dif_neg h]

theorem rowCoefficient_unsaturated (A : CBlock (FullSlot n)) (ha : Aᵀ = -A)
    (B : Matrix (Fin k) (FullSlot n) ℂ)
    (hk : k < Module.finrank ℂ (LinearMap.ker A.mulVecLin)) :
    rowCoefficient A B = 0 := by
  by_cases h : fitsDegree n k
  · rw [rowCoefficient, dif_pos h]
    apply orderedInsertion_unsaturated _ _ ha
    rwa [Fintype.card_congr (consecutiveRows h), Fintype.card_fin]
  · exact rowCoefficient_missing _ _ h

def rowDensity (β : ℝ) (f : BoxGauge n → ℂ)
    (B : BoxGauge n → Matrix (Fin k) (FullSlot n) ℂ) (U : BoxGauge n) : ℂ :=
  (gaugeDensity β U : ℂ) * f U * rowCoefficient (majoranaMatrix U 0) (B U)

def rowMean (β : ℝ) (f : BoxGauge n → ℂ) (B : BoxGauge n → Matrix (Fin k) (FullSlot n) ℂ) :
    ℂ := (∫ U, rowDensity β f B U ∂boxHaar n) / (majoranaPartition n β : ℂ)

theorem rowDensity_continuous (β : ℝ) {f : BoxGauge n → ℂ}
    {B : BoxGauge n → Matrix (Fin k) (FullSlot n) ℂ} (hf : Continuous f) (hb : Continuous B) :
    Continuous (rowDensity β f B) :=
  ((Complex.continuous_ofReal.comp (gaugeDensity_continuous β)).mul hf).mul
    (rowCoefficient_continuous (continuous_slice_link majoranaMatrix majoranaMatrix_continuous 0) hb)

theorem rowDensity_integrable (β : ℝ) {f : BoxGauge n → ℂ}
    {B : BoxGauge n → Matrix (Fin k) (FullSlot n) ℂ} (hf : Continuous f) (hb : Continuous B) :
    Integrable (rowDensity β f B) (boxHaar n) :=
  (rowDensity_continuous β hf hb).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem rowMean_empty (hn : Even n) (β : ℝ) (f : BoxGauge n → ℂ)
    (B : BoxGauge n → Matrix (Fin 0) (FullSlot n) ℂ) :
    rowMean β f B = ∫ U, f U ∂vacuumLaw n β := by
  rw [← sourceMean_empty (L := Fin 0) hn β f (fun _ => 0)]
  simp only [rowMean, sourceMean, rowDensity, sourceDensity, rowCoefficient_vacuum,
    orderedInsertion_vacuum]

theorem rowMean_missing (β : ℝ) (f : BoxGauge n → ℂ)
    (B : BoxGauge n → Matrix (Fin k) (FullSlot n) ℂ) (h : ¬fitsDegree n k) :
    rowMean β f B = 0 := by
  simp [rowMean, rowDensity, rowCoefficient_missing _ _ h]

end XuGap

#print axioms XuGap.groupedTop_empty
#print axioms XuGap.rowCoefficient_vacuum
#print axioms XuGap.rowCoefficient_change
#print axioms XuGap.rowCoefficient_gauge
#print axioms XuGap.rowCoefficient_unsaturated
#print axioms XuGap.rowDensity_continuous
#print axioms XuGap.rowDensity_integrable
#print axioms XuGap.rowMean_empty
#print axioms XuGap.rowMean_missing
