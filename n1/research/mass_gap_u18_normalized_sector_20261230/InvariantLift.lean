import PhysicalSector.WordLift
import PhysicalSector.ColourAction
import PhysicalSector.ColourMean

/-! Lift an invariant element. The different word lengths are averaged
on the same compact group. Only the image of their sum needs to be fixed. -/
noncomputable section
open LatticeGap XuGap.ActualFiniteSU2OverlapU01 MeasureTheory
open LatticeDag.RingSplit.FreeModel
namespace PhysicalSector

theorem mean_fixed {n k : ℕ} {p : Raw} (hp : p ∈ wordBlock n k ⊓ rawDim n) :
    ∃ q ∈ wordBlock n k ⊓ polyDim n, ∀ L : Raw →ₗ[ℂ] ℂ,
      L q = ∫ u : SU2, L (turn u⁻¹ p) ∂gaugeHaar := by
  obtain ⟨q,hq,e⟩ := average_block hp
  refine ⟨q,⟨hq.1,hq.2,fun v => ?_⟩,e⟩
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro L
  rw [map_sub, sub_eq_zero, e]
  have a (u : SU2) : turn v (turn u⁻¹ p) = turn ((v⁻¹ * u)⁻¹) p := by
    rw [mul_inv_rev, inv_inv]
    exact DFunLike.congr_fun (turn_after _ _) _
  have r := e (L.comp (turn v).toLinearMap)
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, a] at r
  exact r.trans (integral_mul_left_eq_self (fun u : SU2 => L (turn u⁻¹ p)) v⁻¹)

theorem raw_lifts (n : ℕ) (y : Alg) (hy : y ∈ Submodule.span ℂ
    (LatticeDag.RingSplit.FreeModel.word '' {L | L ≠ [] ∧ (∀ l ∈ L, l.Good) ∧ wt L ≤ n})) :
    ∃ p : Fin (n+1) → Raw, (∀ k, p k ∈ wordBlock n k.val ⊓ rawDim n) ∧
      jetSymbol (∑ k, p k) = y := by
  induction hy using Submodule.span_induction with
  | zero => exact ⟨0, fun _ => zero_mem _, by simp⟩
  | add _ _ _ _ hi hj =>
    obtain ⟨p,hp,ep⟩ := hi
    obtain ⟨q,hq,eq⟩ := hj
    exact ⟨p+q, fun i => add_mem (hp i) (hq i), by simp only [Pi.add_apply,
      Finset.sum_add_distrib, map_add, ep, eq]⟩
  | smul c _ _ ih =>
    obtain ⟨p,hp,e⟩ := ih
    exact ⟨c • p, fun i => Submodule.smul_mem _ _ (hp i),
      by simp only [Pi.smul_apply, ← Finset.smul_sum, map_smul, e]⟩
  | mem _ h =>
    obtain ⟨L,⟨e,g,w⟩,rfl⟩ := h
    have l : L.length ≤ wt L := by
      simpa [wt] using List.card_nsmul_le_sum (L.map Name.wt) 1
        (by simp only [Name.wt, List.mem_map]; rintro _ ⟨b,_,rfl⟩; omega)
    let i : Fin (n+1) := ⟨L.length, Nat.lt_succ_of_le (l.trans w)⟩
    obtain ⟨p,hp,ep⟩ := lift_word L g
    refine ⟨fun j => if j = i then p else 0, fun j => ?_, by simpa using ep⟩
    dsimp only
    split
    · rename_i hji
      subst j
      have z : L.length ≠ 0 := by simpa using e
      exact ⟨block_mono w hp, block_raw n _ z (block_mono w hp)⟩
    exact zero_mem _

set_option maxHeartbeats 600000 in
theorem invariant_lift (n : ℕ) (y : Alg) (hy : y ∈ Low n) :
    ∃ q : Fin (n+1) → Raw, (∀ k, q k ∈ lengthSpace k.val ⊓ polyDim n) ∧
      (∑ k, jetSymbol (q k)) = y := by
  obtain ⟨p,hp,ep⟩ := raw_lifts n y hy.1
  choose q hq e using fun k => mean_fixed (hp k)
  refine ⟨q,fun k => ⟨block_length _ _ (hq k).1,(hq k).2⟩, ?_⟩
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro L
  rw [map_sub, sub_eq_zero, map_sum]
  let T := L.comp jetSymbol.toLinearMap
  change ∑ k, T (q k) = _
  simp_rw [fun k => e k T]
  rw [← integral_finset_sum _ (fun k _ => turn_integrable (hp k).2 T)]
  have h (u : SU2) : ∑ k, T (turn u⁻¹ (p k)) = L y := by
    rw [← map_sum, ← map_sum]
    change L (jetSymbol (turn u⁻¹ (∑ k, p k))) = _
    rw [invariant_symbol (n := n) (by rw [ep]; exact hy), ep]
  simp [h, integral_const, Measure.real]

#print axioms PhysicalSector.mean_fixed
#print axioms PhysicalSector.raw_lifts
#print axioms PhysicalSector.invariant_lift
end PhysicalSector
