import SelectedSector.AlternatingPair

/-! The antisymmetric representative depends only on the classical
class. This identifies the whole six-dimensional space, not just a
single bilinear. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open LatticeGap LatticeDag.Symmetry LatticeDag.OneMap

open MassLift

def readPair : Third →ₗ[ℂ] Raw :=
  spinBasis.constr ℂ (fun p => alternate (singletRaw p.val.1 p.val.2))

theorem readPair_ordered {α β : Fin 4} (h : α < β) :
    readPair (labelOf _ (singletRaw_mem α β)) = alternate (singletRaw α β) := by
  let p : SpinPair := ⟨(α,β),h⟩
  have e : labelOf _ (singletRaw_mem α β) = spinBasis p := by
    rw [spinBasis,Basis.mk_apply]
    rfl
  rw [e,readPair,Basis.constr_basis]

theorem readPair_singlet (α β : Fin 4) :
    readPair (labelOf _ (singletRaw_mem α β)) = alternate (singletRaw α β) := by
  have e : labelOf _ (singletRaw_mem α β) = -labelOf _ (singletRaw_mem β α) :=
    Subtype.ext (Subtype.ext (class_swap α β))
  rcases lt_trichotomy α β with h|rfl|h
  · exact readPair_ordered h
  · have k : (2:ℂ) • labelOf _ (singletRaw_mem α α) = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp e
    rw [(smul_eq_zero.mp k).resolve_left (by norm_num),map_zero,alternate_pair,sub_self,smul_zero]
  · rw [e,map_neg,readPair_ordered h,alternate_swap α β]

theorem readPair_class {P : Raw} (hp : P ∈ polyDim 6) :
    readPair (labelOf P hp) = alternate P := by
  have mem : P ∈ rawPairs := invariant_pairs.le hp
  revert hp
  induction mem using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨⟨α,β⟩,rfl⟩ := h
    exact fun _ => readPair_singlet α β
  | zero =>
    intro h
    rw [show labelOf 0 h = 0 from Subtype.ext (Subtype.ext (map_zero classicalZero.mkQ)),
      map_zero,map_zero]
  | add P Q hp hq hi hj =>
    intro h
    have a := invariant_pairs.ge hp
    have b := invariant_pairs.ge hq
    have e : labelOf _ h = labelOf _ a + labelOf _ b :=
      Subtype.ext (Subtype.ext (map_add classicalZero.mkQ P Q))
    rw [e,map_add,hi a,hj b,map_add]
  | smul c P hp hi =>
    intro h
    have a := invariant_pairs.ge hp
    have e : labelOf _ h = c • labelOf _ a :=
      Subtype.ext (Subtype.ext (map_smul classicalZero.mkQ c P))
    rw [e,map_smul,hi a,map_smul]

theorem alternate_eq {P Q : Raw} (hp : P ∈ polyDim 6) (hq : Q ∈ polyDim 6) :
    alternate P = alternate Q ↔ classicalZero.mkQ P = classicalZero.mkQ Q := by
  constructor
  · intro h
    rw [← (alternate_six hp).2, h, (alternate_six hq).2]
  · intro e
    rw [← readPair_class hp,← readPair_class hq,
      show labelOf P hp = labelOf Q hq from Subtype.ext (Subtype.ext e)]

#print axioms XuGap.SelectedSector.readPair
#print axioms XuGap.SelectedSector.readPair_ordered
#print axioms XuGap.SelectedSector.readPair_singlet
#print axioms XuGap.SelectedSector.readPair_class
#print axioms XuGap.SelectedSector.alternate_eq
end XuGap.SelectedSector
