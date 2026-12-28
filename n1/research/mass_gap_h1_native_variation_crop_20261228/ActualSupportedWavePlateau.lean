import XuGap.WavePlateau
import XuGap.BoostPatch
noncomputable section
open MeasureTheory Real Filter Topology
open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap
variable {X Z Y κ : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
 [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X] [SecondCountableTopology X]
 [MeasurableSpace Z] [TopologicalSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
 {μ : Measure X} {ν : Measure Z} {M : ℝ} (W : FiniteWaves κ Y)
theorem FiniteWaves.plateau_eventually_support {f : X → ℂ} {g : Z → ℂ}
    (hf : Integrable f μ) (hg : Integrable g ν)
    {φ : X → κ → ℂ} {ψ : Z → κ → ℂ} (z : Z)
    (cf : ∀ k, Continuous fun x => φ x k) (cg : ∀ k, Continuous fun y => ψ y k)
    (nf : ∀ k x, ‖φ x k‖ = 1) (ng : ∀ k y, ‖ψ y k‖ = 1) (hz : ∀ k, ψ z k = 1)
    {A : X → Z → Y}
    (hb : ∀ n x y, ‖W.eval n (fun k => φ x k * ψ y k)‖ ≤ M)
    (hl : ∀ x y, Tendsto (fun n => W.eval n (fun k => φ x k * ψ y k))
      atTop (𝓝 (A x y)))
    (h : ∀ᶠ n in atTop, ∀ i, i < W.size n → W.coeff n i ≠ 0 →
      (∫ x, f x * φ x (W.freq n i) ∂μ) ≠ 0 →
      (∫ y, g y * ψ y (W.freq n i) ∂ν) = 1) :
    (∫ x, f x • A x z ∂μ) = ∫ x, f x • (∫ y, g y • A x y ∂ν) ∂μ := by
  have fi := fun k => phase_times hf (cf k) (nf k)
  have base := W.test hf cf fi (M := M) (A := fun x => A x z)
    (fun n x => by simpa only [hz, mul_one] using hb n x z)
    (fun x => by simpa only [hz,mul_one] using hl x z)
  let b (k : κ) := ∫ y, g y * ψ y k ∂ν
  have mid (x : X) (k : κ) :
      (∫ y, g y * (φ x k * ψ y k) ∂ν) = φ x k * b k := by
    unfold b
    rw [← integral_const_mul]
    simp only [mul_left_comm _ (φ x k)]
  have ci (x : X) (k : κ) : Continuous (fun y => φ x k * ψ y k) :=
    continuous_const.mul (cg k)
  have gi (x : X) (k : κ) : Integrable (fun y => g y * (φ x k * ψ y k)) ν :=
    phase_times hg (ci x k) (fun y => by rw [norm_mul,nf,ng,mul_one])
  have limit (x : X) : Tendsto (fun n => W.eval n (fun k => φ x k * b k))
      atTop (𝓝 (∫ y, g y • A x y ∂ν)) := by
    simpa only [mid] using W.test hg (ci x) (gi x) (fun n y => hb n x y) (hl x)
  have bound (n : ℕ) (x : X) : ‖W.eval n (fun k => φ x k * b k)‖ ≤ (∫ y, ‖g y‖ ∂ν) * M := by
    simpa only [mid] using W.test_bound hg (gi x) (fun n y => hb n x y) n
  have fo (k : κ) : Integrable (fun x => f x * (φ x k * b k)) μ := by
    simp_rw [← mul_assoc]
    exact (fi k).mul_const (b k)
  have top := W.test hf (φ := fun x k => φ x k * b k)
    (fun k => (cf k).mul continuous_const) fo bound limit
  apply tendsto_nhds_unique base (top.congr' ?_)
  filter_upwards [h] with n hn
  unfold FiniteWaves.eval
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hz':W.coeff n i=0
  · simp [hz']
  · have e:(∫ x,f x*(φ x (W.freq n i)*b (W.freq n i)) ∂μ)=
      (∫ x,f x*φ x (W.freq n i) ∂μ):=by
      simp_rw [←mul_assoc,integral_mul_const]
      by_cases h0:(∫ x,f x*φ x (W.freq n i) ∂μ)=0
      · rw [h0,zero_mul]
      · rw [show b (W.freq n i)=1 from hn i (Finset.mem_range.mp hi) hz' h0,mul_one]
    exact congrArg (fun z:ℂ=>z • W.coeff n i) e

#print axioms XuGap.FiniteWaves.plateau_eventually_support
end XuGap
