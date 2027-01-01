import NullTwist.Dual
import NullTwist.Direction
import NullTwist.Tests

/-! A rank-one change in the space of permitted renormalizations. It preserves parity and is zero through the exterior map at every lattice point. -/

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

variable {tr : Trajectory} {R S : Renormalization tr} {b : Label →ₗ[ℂ] ℂ}

def Shift (R S : Renormalization tr) (b : Label →ₗ[ℂ] ℂ) : Prop :=
  ∀ V, fam S V = fam R V + b V • perturb tr

theorem exists_shift (R : Renormalization tr) (b : Label →ₗ[ℂ] ℂ) :
    ∃ S, Shift R S b := by
  have h : IsRen tr (fam R + b.smulRight (perturb tr)) := by
    intro n V hv
    change OneMap.Good tr n (fam R V + b V • perturb tr)
    by_cases e : 6 ≤ n
    · exact (isRen_fam R n V hv).add ((perturb_good tr e).smul _)
    · have a := labelDim_mono (show n ≤ 5 by omega) hv
      rw [labelDim_five,Submodule.mem_bot] at a
      subst V
      rw [map_zero b,zero_smul,add_zero]
      exact isRen_fam R n _ hv
  obtain ⟨S,e⟩ := h.exists_ren
  exact ⟨S,fun V => LinearMap.congr_fun e V⟩

theorem Shift.same_at (h : Shift R S b) (V : Label) :
    same tr (fam S V) (fam R V) := by
  rw [h V]
  exact unchanged _ _ _

theorem Shift.parity (h : Shift R S b) (a : Aligned R)
    (e : ∀ V, b (lpar V) = b V) (V : Label) :
    fam S (lpar V) = fpar (fam S V) := by
  rw [h _,h _,aligned_parity a,e,map_add,map_smul,perturb_parity]

theorem Shift.compatible_all (h : Shift R S b) (a : Aligned R)
    (G : Set Label) (A : Submodule ℂ Fam) : compatible S G A := by
  intro W _ z hz
  rw [h _, map_add, map_smul, perturb_turn, ← (aligned_iff _).mp a,
    eigen hz, map_smul,smul_add,add_sub_add_left_eq_sub]
  exact (radical tr A).sub_mem ((radical tr A).smul_mem _ (perturb_null tr A))
    ((radical tr A).smul_mem _ ((radical tr A).smul_mem _ (perturb_null tr A)))

end NullTwist

#print axioms NullTwist.exists_shift
#print axioms NullTwist.Shift.same_at
#print axioms NullTwist.Shift.parity
#print axioms NullTwist.Shift.compatible_all
