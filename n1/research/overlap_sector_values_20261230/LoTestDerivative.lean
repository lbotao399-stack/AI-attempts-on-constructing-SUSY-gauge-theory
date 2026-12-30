import LoOrbit

/-!
# Differentiation of a test orbit can be moved across an inner product
-/
noncomputable section
open MeasureTheory Filter Topology Set Asymptotics
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory LorentzGerm
namespace LorentzFirst
variable {T : Theory} {v w : T.H}

theorem at_boost (h : HasDerivAt (fun s : ℝ => T.U.lor (boost s) v) w 0)
    (b : ℝ) : HasDerivAt (fun s : ℝ => T.U.lor (boost s) v) (T.U.lor (boost b) w) b := by
  let L := (T.U.lor (boost b)).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  have e := L.hasFDerivAt.comp_hasDerivAt 0 h
  rw [hasDerivAt_iff_isLittleO_nhds_zero] at e ⊢
  exact e.congr (fun s => by
    change T.U.lor (boost b) (T.U.lor (boost (0+s)) v) -
      T.U.lor (boost b) (T.U.lor (boost 0) v) - s • T.U.lor (boost b) w = _
    rw [zero_add,boost_add,boost_zero,map_mul]
    simp) (fun _ => rfl)

theorem move_inner (T : Theory) (s : ℝ) (x y : T.H) :
    ⟪T.U.lor (boost s) x,y⟫_ℂ = ⟪x,T.U.lor (boost (-s)) y⟫_ℂ := by
  rw [← (T.U.lor (boost s)).inner_map_map x (T.U.lor (boost (-s)) y)]
  have e : T.U.lor (boost s) (T.U.lor (boost (-s)) y) = y := by
    change (T.U.lor (boost s) * T.U.lor (boost (-s))) y = y
    rw [← map_mul,← boost_add,add_neg_cancel,boost_zero,map_one]
    rfl
  rw [e]

theorem test_derivative (h : HasDerivAt (fun s : ℝ => T.U.lor (boost s) v) w 0)
    (x : T.H) (b : ℝ) : HasDerivAt (fun s => ⟪v,T.U.lor (boost (-s)) x⟫_ℂ)
      ⟪T.U.lor (boost b) w,x⟫_ℂ b := by
  have e := HasDerivAt.inner ℂ (at_boost h b) (hasDerivAt_const b x)
  simpa only [inner_zero_right,zero_add,move_inner] using e

#print axioms LorentzFirst.at_boost
#print axioms LorentzFirst.move_inner
#print axioms LorentzFirst.test_derivative
end LorentzFirst
