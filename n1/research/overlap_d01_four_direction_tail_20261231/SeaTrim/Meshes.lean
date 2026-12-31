import SeaTrim.Reverse

/-! One disk controls the variation of the whole path on arbitrary finite meshes. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaTrim

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths hiding expansion
open SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
open SeaChiral
open SeaMeasured
open SeaFour
open OriginalMeasure.Occupied (fieldKet field_read blade)
open SeaRoster
open SeaSquare

def alignPhase (v : ℂ) : ℂ := (‖v‖ : ℂ) / v

theorem phase_le (v : ℂ) : ‖alignPhase v‖ ≤ 1 := by
  by_cases h : v = 0
  · simp [alignPhase,h]
  rw [alignPhase,norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr h)]

theorem phase_value (v : ℂ) : alignPhase v * v = (‖v‖ : ℂ) := by
  by_cases h : v = 0
  · simp [h]
  exact div_mul_cancel₀ _ h

variable {k : ℕ} {t r A C : ℝ} {V : ℂ → ℝ → ℂ}

theorem mesh_control (hr : 0 < r) (hr' : r ≤ 1)
    (p : ∀ m, ReverseAt k (fun z => V z m))
    (h : ∀ z : ℂ, ‖z‖ = r → PathBound t A C (V z))
    (n : ℕ) (q : ℕ → ℝ) (s : Monotone q) (l : 0 ≤ q 0) (u : q n ≤ t) :
    r^k * SeaChiral.length (V 1) n q ≤ C * A := by
  let w (i : ℕ) (z : ℂ) := V z (q (i+1)) - V z (q i)
  let f (z : ℂ) := ∑ i ∈ Finset.range n, alignPhase (w i 1) * w i z
  have rev : ReverseAt k f :=
    reverse_sum (u:=fun i z => alignPhase (w i 1) * w i z) (Finset.range n)
      fun i _ => reverse_scale (reverse_sub (p _) (p _)) _
  have q1 : ‖f 1‖ = SeaChiral.length (V 1) n q := by
    simp only [f,phase_value,← Complex.ofReal_sum,Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg (w i 1))]
    rfl
  rw [← q1]
  apply on_circle hr hr' rev
  intro z hz
  refine (norm_sum_le _ _).trans (le_trans ?_ ((h z hz).walk n q s l u))
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (phase_le _)

theorem circle_path (hr : 0 < r) (hr' : r ≤ 1)
    (p : ∀ m, ReverseAt k (fun z => V z m))
    (h : ∀ z : ℂ, ‖z‖ = r → PathBound t A C (V z)) :
    PathBound t (A / r^k) C (V 1) := by
  have q0 := h r ((Complex.norm_real r).trans (Real.norm_of_nonneg hr.le))
  refine ⟨div_nonneg q0.nn (by positivity), q0.cost, ?_, ?_⟩
  · intro m hm
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact on_circle (k:=k) (f:=fun z => V z m) (A:=A) hr hr' (p m) (fun z hz => (h z hz).size m hm)
  intro n q s l u
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
  exact mesh_control (k:=k) (V:=V) (A:=A) (C:=C) hr hr' p h n q s l u

#print axioms XuGap.SeaTrim.alignPhase
#print axioms XuGap.SeaTrim.phase_le
#print axioms XuGap.SeaTrim.phase_value
#print axioms XuGap.SeaTrim.mesh_control
#print axioms XuGap.SeaTrim.circle_path

end XuGap.SeaTrim
