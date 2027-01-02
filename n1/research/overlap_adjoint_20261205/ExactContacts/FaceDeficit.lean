import ExactContacts.GaugeCost
import Recon.Proof.Partition

/-!
# The Wilson action deficit on the original two link laws
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeGap LatticeGap.Xi ExactContacts.Marked ExactContacts.Radial
namespace ExactContacts.Curvature

variable {n : ℕ} [NeZero n] {β t c C : ℝ}

open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01

/-- False is the four-AP ensemble. True uses one period of the actual magnetic cover. -/
def face (P : Bool) (U : Config n) (x : Site n) (μ ν : Fin 4) : Mat2 :=
  if P then plaquette (Magnetic.lift U) (Magnetic.embed x) μ ν else plaquette U x μ ν

def bare (P : Bool) (β : ℝ) (U : Config n) : ℝ :=
  if P then Magnetic.gaugeDensity β U else gaugeDensity β U

def deficit (P : Bool) (U : Config n) : ℝ :=
  6*(n:ℝ)^4 - Recon.Partition.action (face P U)

theorem face_sq (P : Bool) (U : Config n) (x : Site n) (μ ν : Fin 4) :
    ‖1-face P U x μ ν‖^2 = 2-traceReal (face P U x μ ν) := by
  unfold face
  split <;> rw [LatticeMove.plaquette_eq,fundamental_chord_sq]

theorem six_per_site (n : ℕ) :
    (∑ _ : Site n, ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then (1:ℝ) else 0) = 6*(n:ℝ)^4 := by
  have e : (∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then (1:ℝ) else 0) = 6 := by
    have f : (∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then (1:ℕ) else 0) = 6 := by decide
    exact_mod_cast f
  rw [e,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  simp [Site]; ring

theorem deficit_eq (P : Bool) (U : Config n) :
    deficit P U = ∑ x, ∑ μ, ∑ ν, if μ < ν then ‖1-face P U x μ ν‖^2/2 else 0 := by
  rw [deficit,←six_per_site,Recon.Partition.action]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ =>
    Finset.sum_congr rfl fun ν _ => ?_
  rw [face_sq]
  split <;> ring

theorem deficit_nonneg (P : Bool) (U : Config n) : 0 ≤ deficit P U := by
  rw [deficit_eq]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg
    fun _ _ => by split <;> positivity

theorem deficit_continuous (P : Bool) : Continuous (deficit (n:=n) P) := by
  refine continuous_const.sub (continuous_finset_sum _ fun x _ => continuous_finset_sum _
    fun μ _ => continuous_finset_sum _ fun ν _ => ?_)
  split_ifs
  · refine (traceReal_continuous.comp ?_).div_const _
    change Continuous (fun U : Config n => face P U x μ ν)
    unfold face
    split
    · exact (plaquette_continuous _ _ _).comp LatticeDag.Periodic.lift_continuous
    exact plaquette_continuous _ _ _
  exact continuous_const

end ExactContacts.Curvature
