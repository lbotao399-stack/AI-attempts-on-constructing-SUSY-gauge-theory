import WeightTurn.Detector

/-! The scalar is visible through the actual exterior map at every site for arbitrary links, including on the fixed gauge-density support. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter Recon.Quarter
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open OrderedIndex LatticeDag.OneMap
namespace WeightTurn

theorem pair_nz : bladeAt 0 * bladeAt 1 ≠ 0 := by
  have p : basis 0 = Pi.single 0 1 := by
    ext1 j;fin_cases j <;> simp [basis]
  have q : basis 1 = Pi.single 1 1 := by
    ext1 j;fin_cases j <;> simp [basis]
  rw [bladeAt,bladeAt,p,q]
  exact two_forms

theorem other (i : Fin 4) (h : 2 ≤ i.val) : bladeAt i = 0 := by
  have p : basis i = 0 := by
    ext1 j
    exact if_neg (by omega)
  rw [bladeAt,p,map_zero]

theorem pair_gap :
    (bladeAt 0 * bladeAt 1 - bladeAt 1 * bladeAt 0) +
      (bladeAt 3 * bladeAt 2 - bladeAt 2 * bladeAt 3) ≠ 0 := by
  have k : bladeAt 1 * bladeAt 0 = -(bladeAt 0 * bladeAt 1) :=
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := ℂ) (basis 1) (basis 0))
  rw [other 3 (by decide),zero_mul,mul_zero,sub_self,add_zero,k,sub_neg_eq_add,
    ←two_smul ℂ]
  exact smul_ne_zero (by norm_num) pair_nz

theorem visible {n : ℕ} [NeZero n] {a : ℝ} (ha : 0 < a) (U : Config n) (x : Site n) :
    exterior n (polyAt a U x density) ≠ 0 := by
  intro h
  let f : Raw →ₐ[ℂ] ExteriorAlgebra ℂ (Fin 2 → ℂ) :=
    ((ExteriorAlgebra.map (detect x)).comp (exterior n)).comp (polyAt a U x)
  have p : f density = 0 := by
    change ExteriorAlgebra.map (detect x) (exterior n (polyAt a U x density)) = 0
    rw [h]
    exact map_zero (ExteriorAlgebra.map (detect x))
  have e (i j : Fin 4) : f (singletRaw i j) =
      (((a^(-(3:ℝ)/2) : ℝ) : ℂ) * (a^(-(3:ℝ)/2) : ℝ)) • (bladeAt i * bladeAt j) :=
    two_rows i j a U x
  simp only [density,map_add,map_sub,e,←smul_sub,←smul_add] at p
  have ne : ((a^(-(3:ℝ)/2) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos ha (-(3:ℝ)/2)).ne'
  exact smul_ne_zero (mul_ne_zero ne ne) pair_gap p

end WeightTurn

#print axioms WeightTurn.pair_nz
#print axioms WeightTurn.other
#print axioms WeightTurn.pair_gap
#print axioms WeightTurn.visible
