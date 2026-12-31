import SectorGap.JetMetric
import SectorGap.JetSpinRows

/-!
# Single-factor inner products for colors and spin

The signs in the spacetime actions will be applied after comparing
the rows. Distinct derivative strings must give orthogonal rows
regardless of their lengths.
-/

noncomputable section
open LatticeGap LatticeDag.Symmetry SectorGap.LocalOrder.Blocks
open XuGap.ActualFiniteSU2OverlapU01
open SectorGap.LocalOrder.Quartic (rotated orthogonal)
namespace SectorGap.LocalOrder.Jets

abbrev letter (p : Factor) : Raw := FreeAlgebra.ι ℂ p
abbrev SpinMatrix := Matrix (Fin 4) (Fin 4) ℂ

theorem atom_pair (p q : Factor) : pairing (letter p) (letter q) = if p = q then 1 else 0 := by
  rw [letter,letter,← word_one,← word_one,pair_words]
  simp

theorem color_rows (u : SU2) : Rows (turn u).toLinearMap := by
  rintro ⟨p,a⟩ ⟨q,b⟩
  have e (p : Factor) : (turn u).toLinearMap (FreeAlgebra.ι ℂ p) =
      ∑ i, rotated u p.2 i • letter (p.1,i) := Wick.turned u p
  have k (a i : Fin 3) : starRingEnd ℂ (rotated u a i) = rotated u a i := by simp [rotated]
  rw [e,e,map_sum pairing,LinearMap.sum_apply]
  by_cases t : p = q
  · subst q
    simp only [map_smulₛₗ pairing,LinearMap.smul_apply,map_sum,map_smul,atom_pair,k,
      Prod.mk.injEq,true_and,smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,
      Finset.mem_univ,if_true,orthogonal]
    simp only [eq_comm]
  simp only [map_smulₛₗ pairing,LinearMap.smul_apply,map_sum,map_smul,atom_pair,
    Prod.mk.injEq,t,false_and,if_false,smul_zero,Finset.sum_const_zero]

def spinLine (M : SpinMatrix) (d : Dirs) (i : Fin 4) (a : Fin 3) :=
  ∑ j, M i j • letter (.gluino d j,a)

theorem spin_rows {M : SpinMatrix} (h : Orthonormal M) (d f : Dirs)
    (i j : Fin 4) (a b : Fin 3) :
    pairing (spinLine M d i a) (spinLine M f j b) =
      if d = f ∧ i = j ∧ a = b then 1 else 0 := by
  unfold spinLine
  rw [map_sum pairing,LinearMap.sum_apply]
  by_cases t : d = f <;> by_cases z : a = b <;>
    simp only [map_smulₛₗ pairing,LinearMap.smul_apply,map_sum,map_smul,atom_pair,
      Prod.mk.injEq,Letter.gluino.injEq,t,z,true_and,and_true,false_and,and_false,if_false,
      smul_zero,Finset.sum_const_zero,smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,
      Finset.mem_univ,if_true]
  simpa only [starRingEnd_apply,mul_comm] using h i j

theorem spin_mixed (M : SpinMatrix) (d f : Dirs) (i j k : Fin 4) (a b : Fin 3) :
    pairing (spinLine M d i a) (letter (.curv f j k,b)) = 0 ∧
    pairing (letter (.curv f j k,b)) (spinLine M d i a) = 0 := by
  simp [spinLine,map_smulₛₗ pairing,LinearMap.sum_apply,atom_pair]

end SectorGap.LocalOrder.Jets

#print axioms SectorGap.LocalOrder.Jets.atom_pair
#print axioms SectorGap.LocalOrder.Jets.color_rows
#print axioms SectorGap.LocalOrder.Jets.spin_rows
#print axioms SectorGap.LocalOrder.Jets.spin_mixed
