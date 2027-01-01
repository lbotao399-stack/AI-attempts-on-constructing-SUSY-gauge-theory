import SeaSquare.Result
import Mathlib.Analysis.Complex.AbsMax

/-! Degree control by reversing the polynomial, including at zero. -/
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

def ReverseAt (k : ℕ) (f : ℂ → ℂ) : Prop :=
  ∀ r : ℝ, ∃ p : ℂ → ℂ, Differentiable ℂ p ∧
    ∀ z : ℂ, z ≠ 0 → p z = z ^ k * f ((r : ℂ) / z)

variable {k e : ℕ} {f g : ℂ → ℂ}

theorem reverse_mono (h : e ≤ k) (a : ℂ) :
    ReverseAt k (fun z => z ^ e * a) := by
  intro r
  refine ⟨fun z => z ^ (k-e) * (r : ℂ)^e * a, by fun_prop, ?_⟩
  intro z hz
  dsimp only
  rw [div_pow, show z^k = z^(k-e)*z^e by rw [← pow_add, Nat.sub_add_cancel h]]
  field_simp
  ring

theorem reverse_zero : ReverseAt k (fun _ => 0) := by
  simpa using reverse_mono (Nat.zero_le k) 0

theorem reverse_sum {ι : Type*} (s : Finset ι) {u : ι → ℂ → ℂ}
    (h : ∀ i ∈ s, ReverseAt k (u i)) :
    ReverseAt k (fun z => ∑ i ∈ s, u i z) := by
  intro r
  choose! p hp he using fun i hi => h i hi r
  refine ⟨fun z => ∑ i ∈ s, p i z, by fun_prop (disch := aesop), ?_⟩
  intro z hz
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => he i hi z hz

theorem reverse_scale (h : ReverseAt k f) (a : ℂ) :
    ReverseAt k (fun z => a * f z) := by
  intro r
  obtain ⟨p,hp,e⟩ := h r
  refine ⟨fun z => a * p z, differentiable_const _ |>.mul hp, fun z hz => ?_⟩
  dsimp only
  rw [e z hz, mul_left_comm]

theorem reverse_sub (h : ReverseAt k f) (i : ReverseAt k g) :
    ReverseAt k (fun z => f z - g z) := by
  intro r
  obtain ⟨p,hp,m⟩ := h r
  obtain ⟨q,hq,n⟩ := i r
  exact ⟨fun z => p z - q z, hp.sub hq, fun z hz => by dsimp only; rw [m z hz,n z hz,mul_sub]⟩

theorem on_circle {r A : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (h : ReverseAt k f)
    (a : ∀ z : ℂ, ‖z‖ = r → ‖f z‖ ≤ A) :
    r^k * ‖f 1‖ ≤ A := by
  obtain ⟨p,hp,e⟩ := h r
  have rq : ‖(r : ℂ)‖ = r := (Complex.norm_real r).trans (Real.norm_of_nonneg hr.le)
  have hb : ∀ z ∈ frontier (Metric.closedBall (0 : ℂ) 1), ‖p z‖ ≤ A := by
    intro z hz
    have q : ‖z‖ = 1 := by simpa [frontier_closedBall, Metric.mem_sphere] using hz
    have nz : z ≠ 0 := by rintro rfl; simp at q
    rw [e z nz,norm_mul,norm_pow,q,one_pow,one_mul]
    exact a _ (by rw [norm_div,rq,q,div_one])
  have hi : (r : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
    simpa only [Metric.mem_closedBall,dist_zero_right,rq] using hr'
  have y := Complex.norm_le_of_forall_mem_frontier_norm_le
    Metric.isBounded_closedBall hp.diffContOnCl hb (subset_closure hi)
  have nr : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rwa [e r nr,div_self nr,norm_mul,norm_pow,rq] at y

#print axioms XuGap.SeaTrim.ReverseAt
#print axioms XuGap.SeaTrim.reverse_mono
#print axioms XuGap.SeaTrim.reverse_zero
#print axioms XuGap.SeaTrim.reverse_sum
#print axioms XuGap.SeaTrim.reverse_scale
#print axioms XuGap.SeaTrim.reverse_sub
#print axioms XuGap.SeaTrim.on_circle

end XuGap.SeaTrim
