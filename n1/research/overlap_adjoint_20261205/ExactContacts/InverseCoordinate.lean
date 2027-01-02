import ExactContacts.InverseRow
import ExactContacts.TrialBlock
import ExactContacts.EnvelopePrice

/-!
# Uniform inverse moments along every quaternion coordinate
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

variable {B r η : ℝ} {m : ℕ} {F : Config n → ℂ} {q : Fin 4 → ℝ}
omit [NeZero n]

theorem inverse_coordinate (e : OnCurves d F)
    (w : radiusSq q = 1) (h : ∀ i, |q i| ≤ 1) (p : 1 ≤ R) (b : 1 ≤ B)
    (a₀ : Fits R B q) (y : 0 ≤ r) (t : 0 < η) (u₀ : J = 4^m) (q₀ : max 1 (r/η) ≤ 2^m)
    (U : Config n) (l : Link n) (v : SU2) (j : Fin 4) (z : Sample J) :
    avg (fun i : Fin J => inverseTest d r η
      (F (Function.update U l (step (partialRow q R (j.val+1) (Function.update z j i)) * v)))) ≤
      rowPrice d B * inverseTest d r η (F (Function.update U l (step (partialRow q R j.val z) * v))) := by
  have a : Function.update (partialRow q R j.val z) j (q j) = partialRow q R j.val z := by
    exact (partial_old q R j z) ▸ Function.update_eq_self j (partialRow q R j.val z)
  have r : 1 ≤ radiusSq (Function.update (partialRow q R j.val z) j (q j)) := by
    rw [a]; exact partial_radius w p _ _
  have c (i : Fin J) := partial_bound h p (j.val+1) (Function.update z j i)
  simp only [partial_new] at c ⊢
  obtain ⟨x,g,f⟩ := a₀ j
  have u := update_section e U l v (partialRow q R j.val z) j R B
  have w₀ : 1 ≤ radiusSq (Function.update (partialRow q R j.val z) j (zoom R B j x)) := by
    rw [f]; exact r
  simpa only [a,f,zoom_trial b p] using
    inverse_row (J:=J) b j g w₀ (fun i => by rw [zoom_trial b p];exact c i) u y t u₀ q₀

end ExactContacts.Fluctuation
