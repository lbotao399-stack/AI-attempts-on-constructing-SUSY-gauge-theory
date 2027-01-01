import NullTwist.Sites

/-! The site kernel is stable under the quarter turn before there is any integration, summation or separation of the external fields. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open LatticeGap LatticeDag LatticeDag.Ordered LatticeDag.Compact LatticeDag.BoundsSplit
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeCharacter MeasureTheory
open LatticeDag.FieldNodes LatticeDag.Xi PairedWords
open LatticeGap.Xi
open OrderedIndex
open LatticeDag.OneMap LatticeDag.Symmetry
namespace NullTwist

open XuGap.OriginalMeasure.Occupied XuGap.Sprint01

variable {n : ℕ}

def spinRows (n : ℕ) : (Slot n → ℂ) →ₗ[ℂ] (Slot n → ℂ) where
  toFun f i := Complex.I ^ signAt i * f i
  map_add' f g := by funext i; simp only [Pi.add_apply,mul_add]
  map_smul' c f := by funext i; simp [mul_left_comm]

theorem spin_unit (i : Slot n) :
    spinRows n (unitRow i) = (Complex.I ^ signAt i) • unitRow i := by
  funext j
  change Complex.I ^ signAt j * unitRow i j =
    Complex.I ^ signAt i * unitRow i j
  by_cases h : j = i
  · rw [h]
  · simp [unitRow,h]

theorem exterior_turn (P : Obs n) :
    OrderedIndex.exterior n (twist n Complex.I P) =
    ExteriorAlgebra.map (spinRows n) (OrderedIndex.exterior n P) := by
  induction P using FreeAlgebra.induction with
  | grade0 c => rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
  | grade1 p =>
    rw [twist_letter,map_smul,exterior_letter,gen,ExteriorAlgebra.map_apply_ι,
      spin_unit,map_smul]
  | add _ _ e f => rw [map_add,map_add,map_add,map_add,e,f]
  | mul _ _ e f => rw [map_mul,map_mul,map_mul,map_mul,e,f]

variable (tr : Trajectory) (i N : ℕ)

def kernelAt : Submodule ℂ Fam where
  carrier := {F | ∀ γ (U : Config (tr.size i N)) (x : Site (tr.size i N)),
    OrderedIndex.exterior _ (polyAt (tr.a N) U x (F i N γ)) = 0}
  zero_mem' := by intro γ U x; simp
  add_mem' := by
    intro F G e h γ U x
    simp only [Pi.add_apply,Finsupp.add_apply,map_add,e γ U x,h γ U x,add_zero]
  smul_mem' := by
    intro c F e γ U x
    simp only [Pi.smul_apply,Finsupp.smul_apply,map_smul,e γ U x,smul_zero]

theorem kernel_turn {F : Fam} (e : F ∈ kernelAt tr i N) :
    familyQuarter F ∈ kernelAt tr i N := by
  intro γ U x
  rw [family_at,← quarter_site,exterior_turn,e γ U x,map_zero]

theorem at_all (F G : Fam) :
    same tr F G ↔ ∀ i N, F - G ∈ kernelAt tr i N := by
  constructor
  · intro h j K γ U x
    simp only [Pi.sub_apply,Finsupp.sub_apply,map_sub,h j K γ U x,sub_self]
  · intro h j K γ U x
    simpa only [Pi.sub_apply,Finsupp.sub_apply,map_sub,sub_eq_zero] using h j K γ U x

end NullTwist

#print axioms NullTwist.spin_unit
#print axioms NullTwist.exterior_turn
#print axioms NullTwist.kernel_turn
#print axioms NullTwist.at_all
