import ExactContacts.NearTarget

/-!
# Randomizing a link in a fixed configuration, with prescribed numerator degree
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

def OnCurves (d : ℕ) (F : Config n → ℂ) : Prop :=
  ∀ {D : ℝ → ℝ} {V : ℝ → Config n}, Quadratic D → Curve D V → Section D d fun t => F (V t)

variable {B : ℝ} {F : Config n → ℂ} {s : ℝ} {q : Fin 4 → ℝ}

omit [NeZero n] in
theorem update_section (e : OnCurves d F) (U : Config n) (l : Link n) (v : SU2)
    (q : Fin 4 → ℝ) (j : Fin 4) (R B : ℝ) :
    Section (fun t => radiusSq (Function.update q j (zoom R B j t))) d fun t =>
      F (Function.update U l (step (Function.update q j (zoom R B j t)) * v)) := by
  have a : AffineRow (fun t => Function.update q j (zoom R B j t)) := by
    intro i
    by_cases r : i = j
    · subst i; simp only [Function.update_self]; exact zoom_degree _ _ _
    simp only [Function.update_of_ne r]
    exact Degree.const _ _
  apply e (quadratic_radius a)
  intro k
  by_cases t : k = l
  · subst k
    simp only [Function.update_self,fund_mul]
    exact (step_plane a).right (quadratic_radius a) _
  simp only [Function.update_of_ne t]
  exact Plane.const (quadratic_radius a) _ _

omit [NeZero n] in
theorem coordinate_avg [NeZero J] (e : OnCurves d F)
    (w : radiusSq q = 1) (h : ∀ i, |q i| ≤ 1) (p : 1 ≤ R) (b : 1 ≤ B)
    (a₀ : Fits R B q) (y : 0 ≤ s)
    (U : Config n) (l : Link n) (v : SU2) (j : Fin 4) (z : Sample J) :
    avg (fun i : Fin J => damp (s * price d J B)
      (F (Function.update U l (step (partialRow q R (j.val+1) (Function.update z j i)) * v)))) ≤
      damp s (F (Function.update U l (step (partialRow q R j.val z) * v))) + excess d J := by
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
    trial_avg (J:=J) b j g w₀ (fun i => by rw [zoom_trial b p];exact c i) u y

end ExactContacts.Fluctuation
