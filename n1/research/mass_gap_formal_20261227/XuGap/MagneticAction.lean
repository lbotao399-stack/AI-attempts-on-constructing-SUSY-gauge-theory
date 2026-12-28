import XuGap.MagneticSeams

/-!
# The physical one-sheet action, including the collar

Absorb the transition functions on outgoing links by a Haar translation.
The corrected square is exactly the square computed on the cover.
-/

noncomputable section
open MeasureTheory Set Topology
open scoped Quaternion
namespace XuGap

variable {n : ℕ}

def magneticSquare (U : BoxGauge n) (x : BoxSite n) (i j : Fin 4) : GaugeSU :=
  magneticFace x i j * squarePath U x i j

theorem magneticSquare_continuous (x : BoxSite n) (i j : Fin 4) :
    Continuous (fun U : BoxGauge n => magneticSquare U x i j) :=
  continuous_const.mul (squarePath_continuous x i j)

theorem magneticSquare_flat (x : BoxSite n) {i j : Fin 4} (h : i ≠ j) :
    magneticSquare (magneticBox n) x i j = 1 := by
  rw [magneticSquare, magneticBox_square x h, magneticFace_sq]

theorem magneticSquare_reverse (U : BoxGauge n) (x : BoxSite n) (i j : Fin 4) :
    magneticSquare U x j i = (magneticSquare U x i j)⁻¹ := by
  rw [magneticSquare, magneticSquare, magneticFace_comm x j i, squarePath_reverse,
    magneticFace_reverse x i j, mul_inv_rev]

theorem magneticSquare_gauge (g : BoxSite n → GaugeSU) (U : BoxGauge n)
    (x : BoxSite n) (i j : Fin 4) :
    magneticSquare (gaugeChange g U) x i j = g x * magneticSquare U x i j * (g x)⁻¹ := by
  rw [magneticSquare, magneticSquare, squarePath_gauge, ← mul_assoc, ← mul_assoc,
    magneticFace_comm x i j (g x), mul_assoc (g x) (magneticFace x i j)]

theorem magneticSquare_adj (U : BoxGauge n) (x : BoxSite n) (i j : Fin 4) :
    adjColor (magneticSquare U x i j) = adjColor (squarePath U x i j) := by
  rw [magneticSquare, adjColor_mul, magneticFace_adj, one_mul]

/-- The edge in direction j seen from the lifted endpoint of the i step. -/
def liftedEdge (V : BoxGauge n) (x : BoxSite n) (i j : Fin 4) : GaugeSU :=
  magneticBox n (x,i) * V (nextSite x i,j) * (magneticBox n (x,i))⁻¹

theorem magneticSquare_lift (V : BoxGauge n) (x : BoxSite n) {i j : Fin 4} (h : i ≠ j) :
    magneticSquare (V * magneticBox n) x i j =
      V (x,i) * liftedEdge V x i j * (liftedEdge V x j i)⁻¹ * (V (x,j))⁻¹ := by
  have he := magneticBox_square x h
  rw [squarePath, magneticBox_transverse x h, magneticBox_transverse x h.symm] at he
  have hs := magneticFace_sq x i j
  have hz : magneticFace x i j *
      (magneticBox n (x,i) * magneticBox n (x,j) * (magneticBox n (x,i))⁻¹) =
      magneticBox n (x,j) := by
    rw [← mul_inv_eq_one, mul_assoc, he, hs]
  have hx : magneticFace x i j * (magneticBox n (x,j) * (magneticBox n (x,i))⁻¹) =
      (magneticBox n (x,i))⁻¹ * magneticBox n (x,j) := by
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← magneticFace_comm, mul_assoc,
      ← mul_assoc _ (magneticBox n (x,j)), hz]
  have slide (u v : GaugeSU) :
      magneticFace x i j * (u * v) = u * (magneticFace x i j * v) := by
    rw [← mul_assoc, magneticFace_comm x i j u, mul_assoc]
  rw [magneticSquare, squarePath, liftedEdge, liftedEdge, Pi.mul_apply, Pi.mul_apply,
    Pi.mul_apply, Pi.mul_apply, magneticBox_transverse x h, magneticBox_transverse x h.symm]
  simp only [mul_inv_rev, inv_inv, mul_assoc]
  rw [slide, slide, slide, ← mul_assoc (magneticBox n (x,j)),
    ← mul_assoc (magneticFace x i j), hx, mul_assoc]

variable [NeZero n]

theorem magneticHaar_lift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : BoxGauge n → E) :
    (∫ V, f (V * magneticBox n) ∂boxHaar n) = ∫ U, f U ∂boxHaar n :=
  integral_mul_right_eq_self _ _

def magneticDensity (β : ℝ) (U : BoxGauge n) : ℝ :=
  ∏ p : BoxFace n, faceWeight β (magneticSquare U p.1 p.2.val.1 p.2.val.2)

theorem magneticDensity_nonneg (β : ℝ) (U : BoxGauge n) : 0 ≤ magneticDensity β U :=
  Finset.prod_nonneg fun _ _ => faceWeight_nonneg _ _

theorem magneticDensity_flat_pos (β : ℝ) : 0 < magneticDensity β (magneticBox n) := by
  unfold magneticDensity
  apply Finset.prod_pos
  intro p _
  rw [magneticSquare_flat p.1 p.2.property.ne]
  exact faceWeight_one_pos _

theorem magneticDensity_continuous (β : ℝ) : Continuous (magneticDensity (n := n) β) :=
  continuous_finset_prod _ fun _ _ => (faceWeight_continuous β).comp (magneticSquare_continuous _ _ _)

theorem magneticDensity_gauge (β : ℝ) (g : BoxSite n → GaugeSU) (U : BoxGauge n) :
    magneticDensity β (gaugeChange g U) = magneticDensity β U := by
  unfold magneticDensity
  apply Finset.prod_congr rfl
  intro p _
  rw [magneticSquare_gauge, faceWeight_conjugate]

theorem magneticDensity_cap {β : ℝ} {U : BoxGauge n} (h : magneticDensity β U ≠ 0)
    (x : BoxSite n) (i j : Fin 4) (hij : i ≠ j) :
    ‖(magneticSquare U x i j : ℍ) - 1‖ < 1 / 120 := by
  apply faceWeight_cap (β := β)
  have a := Finset.prod_ne_zero_iff.mp h
  rcases lt_or_gt_of_ne hij with hl|hl
  · exact a (x, ⟨(i,j), hl⟩) (Finset.mem_univ _)
  · rw [magneticSquare_reverse U x j i, faceWeight_inv]
    exact a (x, ⟨(j,i), hl⟩) (Finset.mem_univ _)

end XuGap

#print axioms XuGap.magneticSquare_continuous
#print axioms XuGap.magneticSquare_flat
#print axioms XuGap.magneticSquare_reverse
#print axioms XuGap.magneticSquare_gauge
#print axioms XuGap.magneticSquare_adj
#print axioms XuGap.magneticSquare_lift
#print axioms XuGap.magneticHaar_lift
#print axioms XuGap.magneticDensity_nonneg
#print axioms XuGap.magneticDensity_flat_pos
#print axioms XuGap.magneticDensity_continuous
#print axioms XuGap.magneticDensity_gauge
#print axioms XuGap.magneticDensity_cap
