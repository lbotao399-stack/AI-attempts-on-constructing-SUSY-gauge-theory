import ChargeLimit.SlidePhase
import ChargeLimit.SlideCancel

/-! Construct every hypothesis of the joint estimate for the original cutoff and actual translated field. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Model
open Tree (Tangent)
open Forest (optimum)
open Laplace (point Ambient)
open Haar (Edge)
variable {P : ℝ → GaugeField N} {A : Tree.Links N} {D : Tree.Links (N*2)}

variable (K : Force.Collar c) (hP : Smooth P) (k : Tangent P A)

lemma q_eq (t : ℝ) (F : Space N) :
    deform P A (cutoff K) t F = prefactor c (P t) (shift A t * F) := by
  rw [deform_eq,cutoff_value]
  rfl

def expansion : Expansion N c where
  toPhase := phase hP k
  q := deform P A (cutoff K)
  j := Taylor.first (deform P A (cutoff K))
  h := Taylor.rem (deform P A (cutoff K))
  cutoff := joint hP A (cutoff_smooth K N)
  first := first_cont hP A (cutoff_smooth K N)
  remainder := rem_cont hP A (cutoff_smooth K N)
  sign := fun t F => (q_eq K t F).symm ▸ Laplace.pre_nn K.valid _ _
  taylor := by
    intro t F
    have h := Taylor.exact_eq (deform P A (cutoff K)) t F
    rw [q_zero k K] at h
    exact h
  cancel_q := cancel_cutoff k hP K
  cancel_a := cancel_action k hP K.valid

lemma entry (β t : ℝ) (F : Space N) :
    (expansion K hP k).q t F * Real.exp ((expansion K hP k).increment β t F) * heat β F =
      Real.exp (Tree.effective A/16 * size β t) * Laplace.integrand β c (P t) (shift A t * F) := by
  change deform P A (cutoff K) t F * Real.exp (-β * (phase hP k).change t F) * heat β F = _
  rw [q_eq K,heat,Laplace.integrand,shift_eq hP k,mul_assoc,← Real.exp_add,mul_left_comm
    (Real.exp _) (prefactor _ _ _),← Real.exp_add,size]
  congr 2
  ring

theorem represents : (expansion K hP k).Represents P (Tree.effective A / 16) := by
  intro β t
  rw [Expansion.relative,Laplace.mean,coordinates P A t β K.valid]
  simp only [entry K hP k,integral_const_mul]

end Model

end ChargeLimit.Thermal
