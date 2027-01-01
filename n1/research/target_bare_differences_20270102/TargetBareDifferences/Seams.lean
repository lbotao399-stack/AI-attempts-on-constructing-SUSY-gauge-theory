import TargetBareDifferences.Slide
import TargetReconstruction.Bare.Reading

/-! Step the unsmeared field itself, including the antiperiodic signs of every generator. -/

namespace TargetBareDifferences
noncomputable section
open Matrix Paper TargetReconstruction

open Classical BareReading
variable {N : ℕ+}

def unit (i : Fin 4) : Point := Pi.single i 1

theorem unit_offset (i : Fin 4) (x : Lattice N) (z : Point) :
    offset x (z + unit i) = offset x z + unitStep i := by
  funext j
  by_cases h : j = i <;> simp [offset, unitStep, unit, h, add_assoc]

theorem unit_sign (i : Fin 4) (x : Lattice N) (z : Point) :
    signs x (z + unit i) =
      signs x z * (if AtSeam i (offset x z) then -1 else 1) := by
  let f := fun (t : Point) (j : Fin 4) => seamSign N ((x j).valMinAbs + t j)
  have decomp (t : Point) :
      signs x t = (∏ j ∈ Finset.univ.erase i, f t j) * f t i :=
    (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
  have rest : (∏ j ∈ Finset.univ.erase i, f (z + unit i) j) =
      ∏ j ∈ Finset.univ.erase i, f z j := by
    refine Finset.prod_congr rfl fun j hj => ?_
    simp [f, unit, (Finset.mem_erase.mp hj).1]
  rw [decomp, decomp, rest, mul_assoc]
  congr 1
  simp only [f, unit, Pi.add_apply, Pi.single_eq_same, ← add_assoc, sign_add, Int.cast_add,
    ZMod.coe_valMinAbs, AtSeam, offset]
  split_ifs <;> rfl

theorem unit_odd (i : Fin 4) (x : Lattice N) :
    (seenGluinos x).comp (moveOdd (unit i)) = (stepGluino i).comp (seenGluinos x) := by
  apply BareReading.hom_ext
  intro q
  simp only [AlgHom.comp_apply, slide_generator, seen, map_smul, gluino_step, unit_sign,
    unit_offset, smul_smul]

theorem unit_links (i : Fin 4) (x : Lattice N) (U : GaugeField (N*2)) :
    moveLinks (unit i) (seenLinks x U) = seenLinks x (stepLinks i U) := by
  funext e
  unfold moveLinks seenLinks stepLinks
  congr 2
  funext j
  change ((2 * (x j).valMinAbs + (e.1 j + unit i j + unit i j) : ℤ) :
      ZMod (N*2 : ℕ+).val) =
    ((2 * (x j).valMinAbs + e.1 j : ℤ) : ZMod (N*2 : ℕ+).val) +
      (unitStep i : Paper.Lattice (N*2)) j + (unitStep i : Paper.Lattice (N*2)) j
  have r : ((unit i j : ℤ) : ZMod (N*2 : ℕ+).val) = (unitStep i : Paper.Lattice (N*2)) j := by
    by_cases h : j = i
    · subst j
      simp only [unit, unitStep, Pi.single_eq_same]
      exact Int.cast_one
    · simp only [unit, unitStep, Pi.single_eq_of_ne h]
      exact Int.cast_zero
  rw [← add_assoc, ← add_assoc, Int.cast_add, Int.cast_add, r]

theorem unit_field (i : Fin 4) (x : Lattice N) (U : GaugeField (N*2)) (v : Bare) :
    bareField x U (slide (unit i) v) = stepGluino i (bareField x (stepLinks i U) v) := by
  unfold bareField
  rw [slide_eval, unit_links, ← AlgHom.comp_apply, unit_odd]; rfl

end
end TargetBareDifferences

#print axioms TargetBareDifferences.unit
#print axioms TargetBareDifferences.unit_offset
#print axioms TargetBareDifferences.unit_sign
#print axioms TargetBareDifferences.unit_odd
#print axioms TargetBareDifferences.unit_links
#print axioms TargetBareDifferences.unit_field
