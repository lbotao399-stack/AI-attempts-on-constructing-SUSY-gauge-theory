import ChargeLimit.GWWard
import ChargeLimit.GHStep

/-! Longitudinal cancellation of the actual real wave response and of the full finite vector and ghost loop sum at every nonzero mass. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.FlatGauge

open Matrix
open Infrared (z)
open FiniteDet (momentum coeff signal)
open Screening (Sites mesh)
open RealWave (R W G Q energy link corners)
variable {N : ℕ+} {i j a b m n p q : Fin 4} {c : Root}
  {k l x y : Lattice N} {h t : ℝ} {f g : Sites N}

theorem cancel (hn : 1 < N.val) (i : Fin 4) (hh : h ≠ 0) :
    RealWave.waves N i i h = 0 := by
  have he (s : Bool) : energy (Screening.shape (opposite N) i s) i h = fun _ => 0 :=
    funext fun t => (ward hn (opposite N) i s t hh).1
  rw [RealWave.waves_eq,RealWave.pair,RealWave.first,RealWave.first,he,he]
  simp [Screening.quad]

theorem longitudinal_loop (hn : 1 < N.val) (i : Fin 4) (hh : h ≠ 0) :
    (∑ k : Lattice N, total i i 1 h (momentum k) (mesh N)) = 0 := by
  have he := cancel hn i hh
  rw [RealWave.waves_eq,RealWave.pair_eq _ _ _ hh,FiniteDet.same _ _ _ hh,
    FiniteDet.trace_eq _ _ _ hh,Int.cast_one,one_mul] at he
  linarith

theorem combined_zero (hn : 1 < N.val) (i : Fin 4) {μ : ℝ} (hm : μ ≠ 0) :
    Holonomy.combined N i i μ = 0 := by
  have hv : Screening.vacuum (opposite N) i i = 0 := by
    have h₀ := Screening.longitudinal hn (opposite N) i false
    have h₁ := Screening.longitudinal hn (opposite N) i true
    unfold Screening.waveResponse Screening.response at h₀ h₁
    simp only [Complex.ofReal_eq_zero] at h₀ h₁
    exact (congrArg₂ (· + ·) h₀ h₁).trans (zero_add _)
  rw [Holonomy.combined,cancel hn i (mul_ne_zero (Screening.mesh_pos N).ne' hm),hv,
    sub_zero,zero_div]

end ChargeLimit.VectorLoop.FlatGauge
