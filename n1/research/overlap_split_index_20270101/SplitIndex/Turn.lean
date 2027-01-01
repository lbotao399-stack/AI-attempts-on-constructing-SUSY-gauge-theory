import SplitIndex.Axes
import SplitIndex.Reflection

/-! Constancy of the index under a transverse-central self-adjoint multiplier. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate ComplexOrder
open XuGap.ActualU1WilsonGapAlgebraU01 XuGap.ActualU1PolarityConvergenceU01
open XuGap.ActualU1MatrixSpectralU01
open XuGap.ActualFiniteSU2OverlapU01 (signCoeff)
open IndexTransport
open WilsonCompare XuGap.ActualU1BlockShiftU01
namespace SplitIndex

variable {I : Type} [Fintype I] [DecidableEq I]
variable {W : WilsonFrame I} {A : Matrix I I ℂ}

theorem valid_pulse (a : Valid W A) (s : star A = A) (t : ℝ) :
    Valid W (pulse A t) := by
  have l := pulse_unit s (by simpa only [s] using a.left) t
  exact ⟨l,Matrix.mul_eq_one_comm.mp l,
    fun i => (pulse_commute (a.spin i).symm t).symm,(pulse_commute a.chir.symm t).symm⟩

theorem turn_cont (μ : Fin 4) (R : ℝ → Matrix I I ℂ) (a : ∀ x, Valid W (R x))
    (h : Continuous R) :
    Continuous fun x => (turn W μ (R x) (a x)).H := by
  have b (j : Fin 4) : Continuous fun x => (turn W μ (R x) (a x)).T j := by
    by_cases q : j = μ
    · simp only [turn,place,if_pos q]
      exact h.mul continuous_const
    · simp only [turn,place,if_neg q]
      exact continuous_const
  have f (j : Fin 4) : Continuous fun x => (turn W μ (R x) (a x)).inc j := by
    have u := b j
    have v := u.star
    exact (continuous_const.sub (continuous_const.smul (u.add v))).add
      (continuous_const.mul (continuous_const.smul (u.sub v)))
  exact continuous_const.mul (continuous_const.add (continuous_finset_sum _ fun i _ => f i))

theorem turn_index [Nonempty I] (w : Tight W) (μ : Fin 4) (a : Valid W A)
    (s : star A = A) (u : ∀ j, μ ≠ j → Commute A (W.T j)) :
    signIndex (turn W μ A a).H = signIndex W.H := by
  let F (t : ℝ) := turn W μ (pulse A t) (valid_pulse a s t)
  have q (t : ℝ) : Tight (F t) :=
    turn_tight w μ _ (fun j d => pulse_commute (u j d) t)
  have c : Continuous fun x => (F x).H :=
    turn_cont μ _ _ (pulse_continuous A)
  have r := IndexTransport.transport F (fun x => (q x).small) c Real.pi 0
  have e : F Real.pi = turn W μ A a := by
    refine frame_ext (fun i => ?_) (fun _ => rfl) rfl
    simp only [F,turn,place,pulse_pi]
  have b : F 0 = W := by
    refine frame_ext (fun i => ?_) (fun _ => rfl) rfl
    by_cases v : i = μ <;> simp [F,turn,place,pulse_zero,v]
  rwa [e,b] at r

end SplitIndex

#print axioms SplitIndex.valid_pulse
#print axioms SplitIndex.turn_cont
#print axioms SplitIndex.turn_index
