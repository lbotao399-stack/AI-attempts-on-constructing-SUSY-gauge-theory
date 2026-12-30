import PairedWords.CellSteps

/-! Arithmetic of integral shifts on the actual four-dimensional finite lattice. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.ActualFiniteSU2OverlapU01 LatticeMove
variable {n m : ℕ} [NeZero n]

theorem cast_value (j : Fin n) : (j.val : Fin n) = j :=
  Fin.ext (Fin.val_cast_of_lt j.isLt)

theorem class_cast (d : ℤ) : cls n d = (d : Fin n) := by
  have hn : (n : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have he : ((cls n d).val : ℤ) + ↑n * (d / n) = d := by
    simp only [cls,Int.toNat_of_nonneg (Int.emod_nonneg d hn)]
    exact Int.emod_add_ediv _ _
  have ht := congrArg (fun u : ℤ => (u : Fin n)) he
  simpa only [Int.cast_add,Int.cast_mul,Int.cast_natCast,Fin.natCast_self,zero_mul,
    add_zero,cast_value] using ht

theorem shifts_comp (x : Site n) (u v : Fin 4 → ℤ) :
    shiftSite v (shiftSite u x) = shiftSite (u+v) x := by
  apply LatticeMove.site_ext
  intro ν
  simp only [coord_shift,Pi.add_apply,class_cast,Int.cast_add,add_assoc]

theorem shifts_zero (x : Site n) : shiftSite 0 x = x := by
  apply LatticeMove.site_ext
  intro ν
  simp [coord_shift,class_cast]

theorem shifts_cover (x y : Site n) : ∃ u : Fin 4 → ℤ, shiftSite u x = y := by
  refine ⟨fun ν => ((coord y ν).val : ℤ) - (coord x ν).val,LatticeMove.site_ext ?_⟩
  intro ν
  simp only [coord_shift,class_cast,Int.cast_sub,Int.cast_natCast,cast_value,add_sub_cancel]

theorem lift_difference {u v : Fin 4 → ℤ}
    (h : ∀ ν, (u ν : Fin n) = (v ν : Fin n)) :
    ∃ d : Fin 4 → ℤ, v = u + fun ν => n * d ν := by
  have hd (ν : Fin 4) : (n : ℤ) ∣ v ν - u ν := by
    apply Int.modEq_iff_dvd.mp
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    simpa using congrArg (ZMod.finEquiv n) (h ν)
  choose d hd' using hd
  exact ⟨d,funext fun ν => by rw [Pi.add_apply,← hd',add_sub_cancel]⟩

#print axioms PairedWords.cast_value
#print axioms PairedWords.class_cast
#print axioms PairedWords.shifts_comp
#print axioms PairedWords.shifts_zero
#print axioms PairedWords.shifts_cover
#print axioms PairedWords.lift_difference

end PairedWords
end
