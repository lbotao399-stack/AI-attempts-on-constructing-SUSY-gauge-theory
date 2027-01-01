import WeightTurn.Scalar
import NullTwist.Bilinear

/-! A fixed two-row exterior detector at any site, on any lattice. It keeps the first two spin components in colour zero. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter Recon.Quarter
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open OrderedIndex LatticeDag.OneMap
namespace WeightTurn

variable {n : ℕ}

def detect (x : Site n) : Occupied.Test (Slot n) →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun v j := v (x,j.castLE (by decide),0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def basis (s : Fin 4) : Fin 2 → ℂ := fun j => if j.val = s.val then 1 else 0

theorem detecting (x : Site n) (s : Fin 4) (a : Fin 3) :
    detect x (unitRow (x,s,a)) = if a = 0 then basis s else 0 := by
  funext j
  by_cases e : a = 0
  · subst a
    simp [detect,unitRow,Pi.single_apply,basis,Fin.ext_iff]
  · simp [detect,unitRow,Pi.single_apply,basis,e,Ne.symm e]

def bladeAt (s : Fin 4) := ExteriorAlgebra.ι ℂ (basis s)

theorem two_rows [NeZero n] (s t : Fin 4) (a : ℝ) (U : Config n) (x : Site n) :
    ExteriorAlgebra.map (detect x) (exterior n (polyAt a U x (singletRaw s t))) =
      (((a^(-(3:ℝ)/2) : ℝ) : ℂ) * (a^(-(3:ℝ)/2) : ℝ)) • (bladeAt s * bladeAt t) := by
  simp only [singletRaw,map_sum,NullTwist.pair_value,map_smul,map_mul,exterior_letter,
    gen,ExteriorAlgebra.map_apply_ι,detecting]
  rw [Finset.sum_eq_single 0]
  · rw [if_pos rfl];rfl
  · intro b _ e
    simp [e]
  · simp

end WeightTurn

#print axioms WeightTurn.detecting
#print axioms WeightTurn.two_rows
