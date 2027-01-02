import SelectedSector.BareSlope
import Recon.Proof.Montel

/-! Extract the two compensated functions and the derivative
of the common bare coupling simultaneously. The bare coupling
itself need not be bounded as the cutoff is removed. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open LatticeGap LatticeDag.Energy ActualFiniteSU2OverlapU01 Recon.Partition
open ActualU1GaugeAdmissionU01 ActualU1GaugeContinuityU01

open Metric
variable {fam : CouplingFamily} (S : Disk fam) (i : ℕ) (c : ℕ → ℕ)

structure PhysicalMontel where
  A : ℂ → ℂ
  P : ℂ → ℂ
  slope : ℂ → ℂ
  holA : DifferentiableOn ℂ A (ball 0 S.R)
  holP : DifferentiableOn ℂ P (ball 0 S.R)
  holB : DifferentiableOn ℂ slope (ball 0 S.R)
  convA : TendstoLocallyUniformlyOn (fun j => S.F i (c j)) A atTop (ball 0 S.R)
  convP : TendstoLocallyUniformlyOn (fun j => S.FP i (c j)) P atTop (ball 0 S.R)
  convB : TendstoLocallyUniformlyOn (fun j => deriv (S.b i (c j))) slope atTop (ball 0 S.R)

theorem physical_montel (size : PartitionSize S) (rate : CouplingRate S) :
    ∃ d : ℕ → ℕ, StrictMono d ∧ Nonempty (PhysicalMontel S i (c ∘ d)) := by
  obtain ⟨M,hM⟩ := size
  obtain ⟨C,hC⟩ := rate
  let G (j N : ℕ) := match j with
    | 0 => S.F i (c N)
    | 1 => S.FP i (c N)
    | _ + 2 => deriv (S.b i (c N))
  let B := max (Real.exp (M*S.L i^4)) C
  have h : ∀ j N, DifferentiableOn ℂ (G j N) (ball 0 S.R) ∧
      ∀ z ∈ ball (0:ℂ) S.R, ‖G j N z‖ ≤ B := by
    rintro (_|_|j) N
    · exact ⟨(hM i _).1,fun z hz => ((hM i _).2.2 z hz).1.trans (le_max_left _ _)⟩
    · exact ⟨(hM i _).2.1,fun z hz => ((hM i _).2.2 z hz).2.trans (le_max_left _ _)⟩
    · exact ⟨(hC i _).1.deriv isOpen_ball,fun z hz =>
        ((hC i _).2 z hz).trans (le_max_right _ _)⟩
  obtain ⟨d,hd,g,hg⟩ := Recon.Family.montel S.R G (fun _ => B) S.pos h
  exact ⟨d,hd,g 0,g 1,g 2,(hg 0).1,(hg 1).1,(hg 2).1,(hg 0).2,(hg 1).2,(hg 2).2⟩

theorem real_moving {R : ℝ} {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {x : ℝ} {u : ℕ → ℝ}
    (h : TendstoLocallyUniformlyOn F f atTop (ball 0 R)) (df : DifferentiableOn ℂ f (ball 0 R))
    (hx : (x:ℂ) ∈ ball (0:ℂ) R) (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun j => (F j (u j)).re) atTop (𝓝 (f x).re) := by
  have t := (Complex.continuous_ofReal.tendsto x).comp hu
  have l := h.tendsto_comp (df.continuousOn _ hx) hx
    (tendsto_nhdsWithin_iff.mpr ⟨t,t.eventually (isOpen_ball.mem_nhds hx)⟩)
  exact (Complex.continuous_re.tendsto _).comp l

#print axioms XuGap.SelectedSector.PhysicalMontel
#print axioms XuGap.SelectedSector.physical_montel
#print axioms XuGap.SelectedSector.real_moving
end XuGap.SelectedSector
