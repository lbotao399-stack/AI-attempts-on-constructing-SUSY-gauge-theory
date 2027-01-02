import ExactContacts.TrialInterpolation

/-!
# Degree on a real line, with complex coefficients and conjugation
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

open Polynomial

def Degree (k : ℕ) (f : ℝ → ℂ) : Prop :=
  ∃ P : ℂ[X], P.natDegree ≤ k ∧ ∀ t : ℝ, eval (t:ℂ) P = f t

namespace Degree

variable {f g : ℝ → ℂ}

theorem const (k : ℕ) (z : ℂ) : Degree k fun _ => z :=
  ⟨C z,by simp,fun _ => eval_C⟩

theorem variable_real : Degree 1 fun t => (t:ℂ) :=
  ⟨X, by simp,fun _ => eval_X⟩

theorem add (a : Degree k f) (b : Degree k g) : Degree k fun t => f t + g t := by
  obtain ⟨p,r,u⟩ := a
  obtain ⟨q,s,v⟩ := b
  exact ⟨p+q, (natDegree_add_le _ _).trans (max_le r s),fun t => by rw [eval_add,u,v]⟩

theorem mul (a : Degree k f) (b : Degree d g) : Degree (k+d) fun t => f t * g t := by
  obtain ⟨p,r,u⟩ := a
  obtain ⟨q,s,v⟩ := b
  exact ⟨p*q, natDegree_mul_le.trans (Nat.add_le_add r s),fun t => by rw [eval_mul,u,v]⟩

theorem scale (a : Degree k f) (z : ℂ) : Degree k fun t => z * f t := by
  simpa only [zero_add] using (const 0 z).mul a

theorem neg (a : Degree k f) : Degree k fun t => -f t := by
  simpa only [neg_one_mul] using a.scale (-1)

theorem conjugate (a : Degree k f) : Degree k fun t => (starRingEnd ℂ) (f t) := by
  obtain ⟨p,r,u⟩ := a
  refine ⟨p.map (starRingEnd ℂ),natDegree_map_le.trans r,fun t => ?_⟩
  dsimp only
  rw [eval_map,← u]
  simpa only [Complex.conj_ofReal] using eval₂_at_apply (p:=p) (starRingEnd ℂ) (t:ℂ)

theorem sum {ι : Type} (s : Finset ι) (f : ι → ℝ → ℂ) (h : ∀ i ∈ s, Degree k (f i)) :
    Degree k (fun t => ∑ i ∈ s, f i t) := by
  convert Finset.sum_induction f (Degree k) (fun _ _ u v => u.add v) (const k 0) h using 1
  funext t
  rw [Finset.sum_apply]

theorem pow (a : Degree k f) (d : ℕ) : Degree (k*d) fun t => f t ^ d := by
  obtain ⟨p,r,u⟩ := a
  refine ⟨p^d,?_,fun t => by rw [eval_pow,u]⟩
  rw [natDegree_pow,mul_comm]
  exact Nat.mul_le_mul_right _ r

end Degree

end ExactContacts.Fluctuation
