import XuGap.GaugeCollar
import Mathlib.Data.ZMod.Basic

/-!
# Four periodic directions and the bare plaquette product

There is one independent SU(2) link per site and positive axis.
The sign on a crossing spinor is separate from the gauge link.
All measures are the unconditioned Haar product. Admissibility
will be deduced from the nonzero weight.
-/

noncomputable section
open MeasureTheory Set Topology
open scoped Quaternion
namespace XuGap

abbrev BoxSite (n : ℕ) := Fin 4 → ZMod n
abbrev BoxEdge (n : ℕ) := BoxSite n × Fin 4
abbrev BoxGauge (n : ℕ) := BoxEdge n → GaugeSU
abbrev BoxPlane := {p : Fin 4 × Fin 4 // p.1 < p.2}
abbrev BoxFace (n : ℕ) := BoxSite n × BoxPlane

variable {n : ℕ}

def nextSite (x : BoxSite n) (i : Fin 4) : BoxSite n := x + Pi.single i 1

theorem nextSite_commute (x : BoxSite n) (i j : Fin 4) :
    nextSite (nextSite x i) j = nextSite (nextSite x j) i :=
  add_right_comm x _ _

def squarePath (U : BoxGauge n) (x : BoxSite n) (i j : Fin 4) : GaugeSU :=
  U (x, i) * U (nextSite x i, j) * (U (nextSite x j, i))⁻¹ * (U (x, j))⁻¹

def gaugeChange (g : BoxSite n → GaugeSU) (U : BoxGauge n) : BoxGauge n :=
  fun e => g e.1 * U e * (g (nextSite e.1 e.2))⁻¹

theorem squarePath_continuous (x : BoxSite n) (i j : Fin 4) :
    Continuous (fun U : BoxGauge n => squarePath U x i j) := by
  have h (e : BoxEdge n) : Continuous (fun U : BoxGauge n => U e) := continuous_apply e
  exact (((h (x, i)).mul (h (nextSite x i, j))).mul (h (nextSite x j, i)).inv).mul
    (h (x, j)).inv

theorem squarePath_one (x : BoxSite n) (i j : Fin 4) : squarePath 1 x i j = 1 := by
  simp [squarePath]

theorem squarePath_reverse (U : BoxGauge n) (x : BoxSite n) (i j : Fin 4) :
    squarePath U x j i = (squarePath U x i j)⁻¹ := by
  simp only [squarePath, mul_inv_rev, inv_inv, mul_assoc]

theorem squarePath_gauge (g : BoxSite n → GaugeSU) (U : BoxGauge n)
    (x : BoxSite n) (i j : Fin 4) :
    squarePath (gaugeChange g U) x i j = g x * squarePath U x i j * (g x)⁻¹ := by
  simp only [squarePath, gaugeChange, nextSite_commute x i j, mul_inv_rev, inv_inv,
    mul_assoc, inv_mul_cancel_left]

theorem plane_count : Fintype.card BoxPlane = 6 := by decide

variable [NeZero n]

theorem boxSite_count (n : ℕ) [NeZero n] : Fintype.card (BoxSite n) = n ^ 4 := by
  simp [BoxSite, Fintype.card_fun, ZMod.card]

theorem boxFace_count (n : ℕ) [NeZero n] : Fintype.card (BoxFace n) = n ^ 4 * 6 := by
  rw [Fintype.card_prod, boxSite_count, plane_count]

def boxHaar (n : ℕ) [NeZero n] : Measure (BoxGauge n) :=
  Measure.pi (fun _ : BoxEdge n => linkHaar)

instance : (boxHaar n).IsHaarMeasure := by unfold boxHaar; infer_instance

instance : IsProbabilityMeasure (boxHaar n) := by unfold boxHaar; infer_instance

instance : (boxHaar n).IsMulRightInvariant := by unfold boxHaar; infer_instance

theorem boxHaar_gauge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : BoxSite n → GaugeSU) (f : BoxGauge n → E) :
    (∫ U, f (gaugeChange g U) ∂boxHaar n) = ∫ U, f U ∂boxHaar n := by
  let l : BoxGauge n := fun e => g e.1
  let r : BoxGauge n := fun e => (g (nextSite e.1 e.2))⁻¹
  change (∫ U, f (l * U * r) ∂boxHaar n) = _
  rw [integral_mul_left_eq_self (fun U => f (U * r)) l, integral_mul_right_eq_self]

def gaugeDensity (β : ℝ) (U : BoxGauge n) : ℝ :=
  ∏ p : BoxFace n, faceWeight β (squarePath U p.1 p.2.val.1 p.2.val.2)

theorem gaugeDensity_nonneg (β : ℝ) (U : BoxGauge n) : 0 ≤ gaugeDensity β U :=
  Finset.prod_nonneg fun _ _ => faceWeight_nonneg _ _

theorem gaugeDensity_one_pos (β : ℝ) : 0 < gaugeDensity β (1 : BoxGauge n) := by
  unfold gaugeDensity
  apply Finset.prod_pos
  intro p _
  rw [squarePath_one]
  exact faceWeight_one_pos _

theorem gaugeDensity_continuous (β : ℝ) : Continuous (gaugeDensity (n := n) β) :=
  continuous_finset_prod _ fun _ _ => (faceWeight_continuous β).comp (squarePath_continuous _ _ _)

theorem gaugeDensity_gauge (β : ℝ) (g : BoxSite n → GaugeSU) (U : BoxGauge n) :
    gaugeDensity β (gaugeChange g U) = gaugeDensity β U := by
  unfold gaugeDensity
  apply Finset.prod_congr rfl
  intro p _
  rw [squarePath_gauge, faceWeight_conjugate]

theorem gaugeDensity_cap {β : ℝ} {U : BoxGauge n} (h : gaugeDensity β U ≠ 0)
    (x : BoxSite n) (i j : Fin 4) (hij : i ≠ j) :
    ‖(squarePath U x i j : ℍ) - 1‖ < 1 / 120 := by
  apply faceWeight_cap (β := β)
  have a := Finset.prod_ne_zero_iff.mp h
  rcases lt_or_gt_of_ne hij with hl|hl
  · exact a (x, ⟨(i,j), hl⟩) (Finset.mem_univ _)
  · rw [squarePath_reverse U x j i, faceWeight_inv]
    exact a (x, ⟨(j,i), hl⟩) (Finset.mem_univ _)

def gaugePartition (n : ℕ) [NeZero n] (β : ℝ) : ℝ :=
  ∫ U, gaugeDensity β U ∂boxHaar n

theorem gaugePartition_pos (n : ℕ) [NeZero n] (β : ℝ) : 0 < gaugePartition n β :=
  integral_pos_of_integrable_nonneg_nonzero (x := 1) (gaugeDensity_continuous β)
    ((gaugeDensity_continuous β).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (gaugeDensity_nonneg β) (gaugeDensity_one_pos β).ne'

theorem gaugeIntegral_gauge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (β : ℝ) (g : BoxSite n → GaugeSU) (f : BoxGauge n → E) :
    (∫ U, gaugeDensity β U • f (gaugeChange g U) ∂boxHaar n) =
      ∫ U, gaugeDensity β U • f U ∂boxHaar n := by
  rw [← boxHaar_gauge g (fun U => gaugeDensity β U • f U)]
  simp only [gaugeDensity_gauge]

end XuGap

#print axioms XuGap.nextSite_commute
#print axioms XuGap.squarePath_continuous
#print axioms XuGap.squarePath_one
#print axioms XuGap.squarePath_reverse
#print axioms XuGap.squarePath_gauge
#print axioms XuGap.plane_count
#print axioms XuGap.boxSite_count
#print axioms XuGap.boxFace_count
#print axioms XuGap.boxHaar_gauge
#print axioms XuGap.gaugeDensity_nonneg
#print axioms XuGap.gaugeDensity_one_pos
#print axioms XuGap.gaugeDensity_continuous
#print axioms XuGap.gaugeDensity_gauge
#print axioms XuGap.gaugeDensity_cap
#print axioms XuGap.gaugePartition_pos
#print axioms XuGap.gaugeIntegral_gauge
