import SelectedSector.OrderedContact
import SelectedSector.ExactInsertion
import SelectedSector.ReadPair

/-! The length-two contraction descends to classical singlets. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.Ordered GoT
open ActualFiniteSU2OverlapU01
variable {n : ℕ} [NeZero n]

theorem unshifted_gluino (U : Config n) (x : Site n) (α : Fin 4) (c : Fin 3) :
    factorAt U x (Letter.gluino [] α,c) = FreeAlgebra.ι ℂ (x,α,c) := by
  change LatticeGap.row ((1 : Op n) (x,α,c)) = _
  simp [LatticeGap.row,Matrix.one_apply]

theorem contact_pair (a : ℝ) (U : Config n) (x : Site n) (α β : Fin 4) :
    contacts n (polyAt a U x (singletRaw α β)) =
    -contacts n (polyAt a U x (singletRaw β α)) := by
  simp only [singletRaw,word,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    map_sum,map_mul,polyAt,FreeAlgebra.lift_ι_apply,unshifted_gluino,smul_mul_smul_comm,
    map_smul,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro c _
  rw [contacts_skew,smul_neg]
  rfl

theorem contact_class (a : ℝ) (U : Config n) (x : Site n)
    {P : Raw} (hp : P ∈ polyDim 6) :
    contacts n (polyAt a U x (alternate P)) = contacts n (polyAt a U x P) := by
  rw [MassLift.invariant_pairs] at hp
  induction hp using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨⟨α,β⟩,rfl⟩ := h
    rw [alternate_pair,map_smul,map_sub,map_smul,map_sub,contact_pair a U x β α,
      sub_neg_eq_add,← two_smul ℂ,smul_smul]
    norm_num
  | zero => rw [map_zero]
  | add _ _ _ _ hi hj => rw [map_add,map_add,map_add,hi,hj,map_add,map_add]
  | smul c _ _ hi => rw [map_smul,map_smul,map_smul,hi,map_smul,map_smul]

theorem contact_null (a : ℝ) (U : Config n) (x : Site n)
    {P : Raw} (hp : P ∈ polyDim 6) (hz : classicalZero.mkQ P = 0) :
    contacts n (polyAt a U x P) = 0 := by
  have he := (alternate_eq hp (zero_mem _)).2 (hz.trans (map_zero classicalZero.mkQ).symm)
  rw [← contact_class a U x hp,he,map_zero,map_zero,map_zero]

theorem ordered_null (a : ℝ) (U : Config n) (x : Site n)
    {P : Raw} (hp : P ∈ polyDim 6) (hz : classicalZero.mkQ P = 0) :
    LatticeDag.Ordered.order (polyAt a U x P) ∈ Exchange.null n := by
  have h := contact_null a U x hp hz
  rw [contacts_apply,sub_eq_zero] at h
  rw [← h]
  exact insertion_null _ (fun α j => Exchange.polyAt_par (MassLift.odd_letter α j) _ _ _) hp hz

#print axioms XuGap.SelectedSector.unshifted_gluino
#print axioms XuGap.SelectedSector.contact_pair
#print axioms XuGap.SelectedSector.contact_class
#print axioms XuGap.SelectedSector.contact_null
#print axioms XuGap.SelectedSector.ordered_null
end XuGap.SelectedSector
