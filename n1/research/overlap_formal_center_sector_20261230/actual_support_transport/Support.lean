import Gate
import Collar

/-! End-to-end supported fixed-field laws. The sign of the lift belongs
to the gauge weight. It disappears only after applying matter. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.Fock
open Actual1655.Physical Majorana1655 MeasureTheory
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Actual1655.Transport
variable {N : Side} {v : ℕ}

theorem corrected_matter (b : Site N → Axis → Axis → Bool) (U : Bkg N)
    (x : Site N) (i j : Axis) :
    matter (corrected b U x i j) = matter (travel U x (square i j)) := by
  unfold corrected
  split
  · rw [map_mul,central_matter,one_mul]
  · rfl

theorem corrected_cap (b : Site N → Axis → Axis → Bool) (U : Bkg N)
    (h : FundamentalCap b U) : PlaqBound matter U (1/60) := by
  intro x i j ne
  have h' := (represented_bound (corrected b U x i j)).trans
    (mul_le_mul_of_nonneg_left (h x i j ne) (by norm_num))
  rw [corrected_matter] at h'
  exact h'.trans (by norm_num)

theorem rotate_norm (q : UNI Slot) (g : E) :
    ‖(rotateMatter q g).val - 1‖ = ‖(matter g).val - 1‖ := by
  have eq : (rotateMatter q g).val - 1 = star q.val * ((matter g).val - 1) * q.val := by
    rw [rotate_entry,mul_sub,mul_one,sub_mul,q.property.1]
  rw [eq,CStarRing.norm_mul_coe_unitary _ q]
  exact CStarRing.norm_coe_unitary_mul (star q) _

theorem support_cap (β : ℝ) (b : Site N → Axis → Axis → Bool)
    (sym : SymmetricFaces b) (U : Bkg N) (h : U ∈ tsupport (gaugeDensity β b)) :
    PlaqBound matter U (1/60) :=
  corrected_cap b U (gauge_support_cap β b sym U h)

theorem support_safe (β : ℝ) (b : Site N → Axis → Axis → Bool)
    (sym : SymmetricFaces b) (U : Bkg N) (h : U ∈ tsupport (gaugeDensity β b)) :
    PlaqBound (rotateMatter axes) U (1/60) ∧
    Safe (physicalFrame U).H ∧ Safe (rotated axes U).H := by
  have c := support_cap β b sym U h
  have a : PlaqBound (rotateMatter axes) U (1/60) := by
    intro x i j ne
    rw [rotate_norm]
    exact c x i j ne
  exact ⟨a,band matter U (seams N) c,band (rotateMatter axes) U (seams N) a⟩

theorem support_band (β : ℝ) (b : Site N → Axis → Axis → Bool)
    (sym : SymmetricFaces b) (U : Bkg N) (h : U ∈ tsupport (gaugeDensity β b)) :
    (1/2 : ℝ) • (1 : Op (Model N)) ≤ (physicalFrame U).H^2 ∧
    ‖(physicalFrame U).H‖ ≤ 13 ∧
    (1/2 : ℝ) • (1 : Op (Model N)) ≤ (rotated axes U).H^2 ∧
    ‖(rotated axes U).H‖ ≤ 13 := by
  have safe := support_safe β b sym U h
  exact ⟨safe.2.1.margin,(physicalFrame U).bounded,safe.2.2.margin,(rotated axes U).bounded⟩

theorem support_pf (β : ℝ) (b : Site N → Axis → Axis → Bool)
    (sym : SymmetricFaces b) (U : Bkg N) (h : U ∈ tsupport (gaugeDensity β b))
    (e : Site N ≃ Fin v) (m : ℂ) :
    pf (realMass e axes U m) Finset.univ = pf (massMatrix e U m) Finset.univ :=
  axes_top e U (support_cap β b sym U h) m true []

theorem support_skew (β : ℝ) (b : Site N → Axis → Axis → Bool)
    (sym : SymmetricFaces b) (U : Bkg N) (h : U ∈ tsupport (gaugeDensity β b))
    (e : Site N ≃ Fin v) (m : ℂ) :
    (realMass e axes U m)ᵀ = -realMass e axes U m := by
  have c := support_cap β b sym U h
  rw [← row_mass e axes axes_pair U c,pencil]
  exact congruence_skew _ _ (affine_skew _ _ (pull_skew e (actual_skew U c)) (end_skew e U) m)

theorem support_client (β : ℝ) (b : Site N → Axis → Axis → Bool)
    (sym : SymmetricFaces b) (U : Bkg N) (h : U ∈ tsupport (gaugeDensity β b))
    (n : ℕ) (even : N.val = 2*n) (e : Site N ≃ Fin (N.val^4))
    (rows : List (Model N → ℂ)) (left : Bool) (d : ℕ)
    (size : 12*N.val^4 = 2*d + rows.length) (m : ℂ) :
    LaplaceInput (realStart e U) (blockCharge false (N.val^4)) m increasing
        (onWave (pf (realMass e axes U m))) ∧
    (inserted left (realMass e axes U m) (pullRows e rows)).ofLp Finset.univ =
        rawPolynomial (numerator left (startMatrix e U) (endMatrix e U) d
          (pullRows e (rows.map (portRow axes))) (ascending (N.val^4))) m ∧
    pf (realMass e axes U 1) Finset.univ = 1 := by
  have c := support_cap β b sym U h
  have a := adjoint_client U c n even e (rows.map (portRow axes)) left d
    (by rw [List.length_map,size]) m
  exact ⟨axes_input e U c m,(axes_top e U c m left rows).trans a.2.1,
    axes_orientation e U n (by rw [even])⟩

theorem support_tests (β : ℝ) (b : Site N → Axis → Axis → Bool)
    (sym : SymmetricFaces b) (U : Bkg N) (h : U ∈ tsupport (gaugeDensity β b))
    (n : ℕ) (even : N.val = 2*n) (e : Site N ≃ Fin (N.val^4))
    (rows : List (Model N → ℂ)) (left : Bool) (d : ℕ)
    (size : 12*N.val^4 = 2*d + rows.length) (g : ℕ → ℂ) :
    let p := numerator left (realStart e U) (blockCharge false (N.val^4))
      d (pullRows e rows) (ascending (N.val^4))
    let q := numerator left (startMatrix e U) (endMatrix e U) d
      (pullRows e (rows.map (portRow axes))) (ascending (N.val^4))
    saturation p g = saturation q g ∧ mass p g = mass q g :=
  axes_tests U (support_cap β b sym U h) n even e rows left d size g

#print axioms corrected_matter
#print axioms corrected_cap
#print axioms rotate_norm
#print axioms support_cap
#print axioms support_safe
#print axioms support_client
#print axioms support_tests
#print axioms support_band
#print axioms support_pf
#print axioms support_skew
end Actual1655.Transport
