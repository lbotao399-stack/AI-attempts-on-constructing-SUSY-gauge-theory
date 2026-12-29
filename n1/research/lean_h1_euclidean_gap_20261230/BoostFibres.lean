import EdgeSymbol

/-!
# Three different positive boost parameters have no common nonzero energy level

This is a pointwise identity on the entire symbol space. At zero energy
the last step fails, as it must for a vacuum representation.
-/
noncomputable section
open scoped InnerProductSpace
namespace XuGap

private theorem roots {a b u v e : ℝ} (hu : 0 < u) (hv : 0 < v) (huv : u ≠ v)
    (f : (u*a + b/u)/2 = e) (g : (v*a + b/v)/2 = e) : a * (u+v) = 2*e := by
  have c : u^2*a + b = 2*e*u := by
    field_simp at f
    nlinarith
  have d : v^2*a + b = 2*e*v := by
    field_simp at g
    nlinarith
  apply mul_left_cancel₀ (sub_ne_zero.mpr huv)
  linarith

theorem three_boosts {e u v w : ℝ} (he : 0 < e)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (n : Spatial) (p : FourMomentum) :
    edgeLevel e (rapidityMap n u p) * edgeLevel e (rapidityMap n v p) *
      edgeLevel e (rapidityMap n w p) = 0 := by
  by_cases a : (rapidityMap n u p).1 = e
  · by_cases b : (rapidityMap n v p).1 = e
    · by_cases c : (rapidityMap n w p).1 = e
      · exfalso
        unfold rapidityMap at a b c
        dsimp only at a b c
        have x := roots hu hv huv a b
        have y := roots hu hw huw a c
        have z : (p.1 - ⟪p.2,n⟫_ℝ) * (v-w) = 0 := by linarith
        have z' := (mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr hvw)
        rw [z', zero_mul] at x
        linarith
      · simp [edgeLevel, c]
    · simp [edgeLevel, b]
  · simp [edgeLevel, a]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem three_contractions (P Q R : H →L[ℂ] H) (x y z : H)
    (hP : ‖P‖ ≤ 1) (hQ : ‖Q‖ ≤ 1)
    (hx : P x = x) (hy : Q y = y) (hz : R z = z) (h : P * Q * R = 0) :
    ‖x‖ ≤ dist x y + dist y z := by
  have t := DFunLike.congr_fun h z
  simp only [ContinuousLinearMap.mul_apply, hz, ContinuousLinearMap.zero_apply] at t
  have eq : x = P (x - y) + P (Q (y - z)) := by
    rw [map_sub, map_sub, map_sub, t, hx, hy, sub_zero, sub_add_cancel]
  have cn (T : H →L[ℂ] H) (a : H) (ht : ‖T‖ ≤ 1) : ‖T a‖ ≤ ‖a‖ := by
    simpa only [one_mul] using T.le_of_opNorm_le ht a
  rw [dist_eq_norm, dist_eq_norm]
  calc
    _ = ‖P (x - y) + P (Q (y - z))‖ := congrArg norm eq
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (cn _ _ hP) ((cn _ _ hP).trans (cn _ _ hQ)))

#print axioms XuGap.three_boosts
#print axioms XuGap.three_contractions
end XuGap
