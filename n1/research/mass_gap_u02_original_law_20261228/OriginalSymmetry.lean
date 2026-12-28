import XuGap.TupleGauge
import XuGap.SectorReadout

/-!
# Gauge covariance of the original finite law, including singular sectors
-/

noncomputable section
open Matrix Module MeasureTheory
namespace XuGap
open ActualFiniteSU2OverlapU01

theorem slotWord_change {N k : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (o : I ≃ Fin N) (hn : 0 < N) (A Y : CBlock I) (B : Matrix (Fin k) I ℂ) :
    slotWord o (Yᵀ * A * Y) (B * Y) = slotWord o A B * Y.det := by
  by_cases h : k ≤ N ∧ (N-k)%2 = 0
  · have hr : k + ((N-k)/2)*2 = N := by omega
    rw [slotWord_top o hn _ _ hr,slotWord_top o hn _ _ hr,sourceTop_change]
  simp only [slotWord_missing o hn _ _ h,zero_mul]

variable {n k : ℕ} [NeZero n]

theorem fieldWord_covariant (G : Site n → SU2) (U : Config n) {β : ℝ}
    (h : ActualFiniteSU2OverlapU01.gaugeDensity β U ≠ 0)
    (m : ℝ) (B : Matrix (Fin k) (Slot n) ℂ) :
    fieldWord (originalChange G U) m k (B * (originalRotation G)ᵀ) = fieldWord U m k B := by
  have he := slotWord_change (slotOrder n) (slotCount_pos n)
    (ActualFiniteSU2OverlapU01.majoranaMatrix (originalChange G U) m)
    (originalRotation G) (B * (originalRotation G)ᵀ)
  rw [originalChange_majorana G U h,Matrix.mul_assoc B,originalRotation_orthogonal,
    Matrix.mul_one,originalRotation_det,mul_one] at he
  exact he.symm

theorem originalChange_haar {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : Site n → SU2) (f : Config n → E) :
    (∫ U, f (originalChange G U) ∂linkMeasure n) = ∫ U, f U ∂linkMeasure n := by
  obtain ⟨g,rfl⟩ := tupleRotation_onto G
  rw [← tupleConfig_integral,← tupleConfig_integral f]
  simp only [originalChange_tuple]
  exact boxHaar_gauge g (fun V => f (tupleConfig n V))

variable (r : ActualU1FiniteRegulator)

theorem actualU1Law_invariant {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : Site r.geometry.n → SU2) (f : r.gaugeConfig → E) :
    (∫ U, f (originalChange G U) ∂actualU1Law r) = ∫ U, f U ∂actualU1Law r := by
  obtain ⟨g,rfl⟩ := tupleRotation_onto G
  have hi (φ : r.gaugeConfig → E) :=
    (actualU1Law_tuple r).integral_comp (tupleConfig_embedding r.geometry.n) φ
  rw [← hi,← hi f]
  simp only [originalChange_tuple]
  exact vacuumLaw_gauge r.geometry.even r.beta g (fun V => f (tupleConfig r.geometry.n V))

theorem originalProduct_covariant (G : Site r.geometry.n → SU2) (U : r.gaugeConfig)
    (B : Matrix (Fin k) r.slots ℂ) :
    originalProduct r (originalChange G U) (B * (originalRotation G)ᵀ) =
      originalProduct r U B := by
  rw [originalProduct,originalProduct,originalChange_density]
  by_cases h : ActualFiniteSU2OverlapU01.gaugeDensity r.beta U = 0
  · simp [h]
  rw [fieldWord_covariant G U h]

theorem originalSector_invariant (G : Site r.geometry.n → SU2) (U : r.gaugeConfig) (k : ℕ) :
    originalChange G U ∈ originalSector r k ↔ U ∈ originalSector r k := by
  simp only [originalSector,Set.mem_setOf_eq,originalActive,originalChange_density]
  apply and_congr_right
  intro h
  have hc : IsUnit (originalRotation G).det := by rw [originalRotation_det]; exact isUnit_one
  have he : (actualU1Form r U).rank = (actualU1Form r (originalChange G U)).rank := by
    rw [actualU1Form,← originalChange_majorana G U h,rank_mul_eq_left_of_isUnit_det _ _ hc,
      rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_transpose _ hc)]
    rfl
  have hf (V : r.gaugeConfig) : (actualU1Form r V).rank + actualU1Nullity r V =
      Fintype.card r.slots := by
    rw [rank,actualU1Nullity,← actualU1Form_kernel,LinearMap.finrank_range_add_finrank_ker,finrank_pi]
  have h1 := hf U
  rw [he] at h1
  have hh := Nat.add_left_cancel ((hf (originalChange G U)).trans h1.symm)
  rw [hh]

end XuGap

#print axioms XuGap.slotWord_change
#print axioms XuGap.fieldWord_covariant
#print axioms XuGap.originalChange_haar
#print axioms XuGap.actualU1Law_invariant
#print axioms XuGap.originalProduct_covariant
#print axioms XuGap.originalSector_invariant
