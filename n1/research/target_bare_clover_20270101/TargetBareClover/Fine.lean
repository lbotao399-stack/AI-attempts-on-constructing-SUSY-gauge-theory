import TargetBareClover.Strength

/-! Two representatives for the same coarse vertex give identical doubled fine roots, also at the wrapped endpoint. -/

namespace TargetBareClover
open TargetReconstruction Paper
open TargetReconstruction.BareTurned
noncomputable section

variable {n : ℕ+}

theorem doubled (x : ZMod n.val) :
    ((2 * x.valMinAbs + 1 : ℤ) : ZMod (n*2 : ℕ+).val) =
      ((2 * x.val + 1 : ℕ) : ZMod (n*2 : ℕ+).val) := by
  have h : (x.valMinAbs : ZMod n.val) = ((x.val : ℤ) : ZMod n.val) := by
    rw [ZMod.coe_valMinAbs,Int.cast_natCast,ZMod.natCast_zmod_val]
  obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp h
  rw [← Int.cast_natCast, ZMod.intCast_eq_intCast_iff_dvd_sub]
  refine ⟨k,?_⟩
  rw [PNat.mul_coe,PNat.val_ofNat]
  push_cast
  linear_combination 2 * hk

def seenPoint (x : Lattice n) (y : Point) : Paper.Lattice (n*2) :=
  fun i => ((2 * (x i).valMinAbs + y i : ℤ) : ZMod (n*2 : ℕ+).val)

theorem seen_center (x : Lattice n) : seenPoint x 1 = fineSite x :=
  funext fun i => doubled (x i)

theorem seen_next (x : Lattice n) (i : Fin 4) :
    seenPoint x (1 + displacement i true) = fineSite x + unitStep i := by
  rw [← seen_center]
  funext j
  simp only [seenPoint,displacement,↓reduceIte,unitStep,Pi.add_apply,Pi.one_apply]
  rw [← add_assoc,Int.cast_add]
  by_cases e : j = i
  · subst j
    rw [Pi.single_eq_same,Pi.single_eq_same,Int.cast_one]
  · rw [Pi.single_eq_of_ne e,Pi.single_eq_of_ne e,Int.cast_zero]

theorem literal_face (x : Lattice n) (U : GaugeField (n*2)) (i j : Fin 4) :
    face (seenLinks x U) i j true true = plaquette U (fineSite x) i j := by
  change U (seenPoint x 1,i) * U (seenPoint x (1 + displacement i true),j) *
    (U (seenPoint x 1,j) * U (seenPoint x (1 + displacement j true),i))⁻¹ = _
  rw [seen_center,seen_next,seen_next]
  rfl

theorem literal_colour (x : Lattice n) (U : GaugeField (n*2)) (i j : Fin 4) (a : Fin 3) :
    signal a (face (seenLinks x U) i j true true) = fieldStrength U x i j a := by
  rw [literal_face]
  rfl

end
end TargetBareClover

#print axioms TargetBareClover.doubled
#print axioms TargetBareClover.seenPoint
#print axioms TargetBareClover.seen_center
#print axioms TargetBareClover.seen_next
#print axioms TargetBareClover.literal_face
#print axioms TargetBareClover.literal_colour
