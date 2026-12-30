import PhysicalSector.WordBlocks
import XuGap.ActualU1SourceWellDefinedU01

/-! Integration takes place in finite-dimensional spaces of original
words. The scalar coefficient identity suffices for both invariance
and preservation of the free image. -/
noncomputable section
open LatticeGap LatticeDag.Symmetry XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU1SourceWellDefinedU01 MeasureTheory
namespace PhysicalSector

theorem turn_word_continuous (l : List Factor) (L : Raw →ₗ[ℂ] ℂ) :
    Continuous fun u : SU2 => L (turn u (word l)) := by
  induction l generalizing L with
  | nil => simp [word, continuous_const]
  | cons b l ih =>
    simp only [show word (b::l) = FreeAlgebra.ι ℂ b * word l by simp [word],
      map_mul, turn_ι, Finset.sum_mul, smul_mul_assoc, map_sum, map_smul]
    exact continuous_finset_sum _ fun i _ =>
      (Complex.continuous_ofReal.comp (adjColor_continuous b.2 i)).smul
        (ih (L.comp (LinearMap.mulLeft ℂ (FreeAlgebra.ι ℂ (b.1,i)))))

theorem turn_continuous {n : ℕ} {p : Raw} (hp : p ∈ rawDim n) (L : Raw →ₗ[ℂ] ℂ) :
    Continuous fun u : SU2 => L (turn u⁻¹ p) := by
  induction hp using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨l,_,_,rfl⟩ := h
    exact (turn_word_continuous l L).comp continuous_inv
  | zero => simp [continuous_const]
  | add _ _ _ _ a b => simp only [map_add]; exact a.add b
  | smul c _ _ a => simp only [map_smul]; exact continuous_const.smul a

theorem turn_integrable {n : ℕ} {p : Raw} (hp : p ∈ rawDim n) (L : Raw →ₗ[ℂ] ℂ) :
    Integrable (fun u : SU2 => L (turn u⁻¹ p)) gaugeHaar :=
  (turn_continuous hp L).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem turn_raw (u : SU2) {n : ℕ} {p : Raw} (hp : p ∈ rawDim n) : turn u p ∈ rawDim n := by
  induction hp using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨l,e,w,rfl⟩ := h
    exact block_raw n _ (by simpa using e) (block_mono w (turn_word_block u l))
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
  | smul _ _ _ a => rw [map_smul]; exact Submodule.smul_mem _ _ a

set_option maxHeartbeats 750000 in
theorem average_block {n k : ℕ} {p : Raw} (hp : p ∈ wordBlock n k ⊓ rawDim n) :
    ∃ q ∈ wordBlock n k ⊓ rawDim n, ∀ L : Raw →ₗ[ℂ] ℂ,
      L q = ∫ u : SU2, L (turn u⁻¹ p) ∂gaugeHaar := by
  let W := wordBlock n k ⊓ rawDim n
  haveI : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le
    (show W ≤ rawDim n from inf_le_right)
  let b := Module.finBasis ℂ W
  choose f hf using fun i => (b.coord i).exists_extend
  let a := fun i u => f i (turn (u:SU2)⁻¹ p)
  let q := ∑ i, (∫ u, a i u ∂gaugeHaar) • b i
  refine ⟨q.val,q.property, fun L => ?_⟩
  have e (u : SU2) : ∑ i, a i u * L (b i).val = L (turn u⁻¹ p) := by
    let z : W := ⟨turn u⁻¹ p,turn_block _ hp.1,turn_raw _ hp.2⟩
    have eq (i) : a i u = b.repr z i := DFunLike.congr_fun (hf i) z
    simp_rw [eq]
    have h := congrArg (L.comp W.subtype) (b.sum_repr z)
    simpa only [map_sum, map_smul, smul_eq_mul, LinearMap.comp_apply, Submodule.subtype_apply] using h
  change L (W.subtype q) = _
  simp only [q, map_sum, map_smul, smul_eq_mul, Submodule.subtype_apply]
  simp_rw [← e]
  rw [integral_finset_sum]
  · simp only [integral_mul_const]
  intro i _
  exact (turn_integrable hp.2 (f i)).mul_const _

#print axioms PhysicalSector.turn_word_continuous
#print axioms PhysicalSector.turn_continuous
#print axioms PhysicalSector.turn_integrable
#print axioms PhysicalSector.turn_raw
#print axioms PhysicalSector.average_block
end PhysicalSector
