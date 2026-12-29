import XuGap.Sprint25Quartet

/-!
Directional derivative of a cluster mean along a single fine link.
Only a differentiable commuting projection is needed. Eigenvectors inside
the cluster can cross. No derivative of an ordered branch is taken.
-/
namespace XuGap.Sprint25
open XuGap.ActualFiniteSU2OverlapU01
open scoped Topology
noncomputable section
variable {n : ℕ}

theorem tangent_trace (P Q H : Op n) (hP : P * P = P)
    (hQ : Q * P + P * Q = Q) (hH : P * H = H * P) :
    Matrix.trace (Q * H) = 0 := by
  have hz : P * Q * P = 0 := by
    have h := congrArg (fun X => P * X) hQ
    simp only [mul_add, ← mul_assoc, hP] at h
    exact add_right_cancel (h.trans (zero_add _).symm)
  have hh : Q * P * H * P = Q * P * H := by
    rw [mul_assoc (Q * P), ← hH, ← mul_assoc, mul_assoc Q P P, hP]
  have h1 : Matrix.trace (Q * P * H) = 0 := by
    rw [← hh, Matrix.trace_mul_comm, ← mul_assoc, ← mul_assoc, hz, zero_mul, Matrix.trace_zero]
  have h2 : Matrix.trace (P * Q * H) = 0 := by
    rw [mul_assoc, Matrix.trace_mul_comm, mul_assoc, ← hH, ← mul_assoc, h1]
  calc
    _ = Matrix.trace ((Q * P + P * Q) * H) := by rw [hQ]
    _ = 0 := by rw [add_mul, Matrix.trace_add, h1, h2, add_zero]

def EntryDeriv (A : ℝ → Op n) (B : Op n) (t : ℝ) : Prop :=
  ∀ i j, HasDerivAt (fun s => A s i j) (B i j) t

theorem EntryDeriv.mul {A B : ℝ → Op n} {X Y : Op n} {t : ℝ}
    (ha : EntryDeriv A X t) (hb : EntryDeriv B Y t) :
    EntryDeriv (fun s => A s * B s) (X * B t + A t * Y) t := by
  intro i j
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.sum (fun k _ => (ha i k).mul (hb k j))

theorem EntryDeriv.adjoint {A : ℝ → Op n} {X : Op n} {t : ℝ} (ha : EntryDeriv A X t) :
    EntryDeriv (fun s => star (A s)) (star X) t := by
  intro i j
  exact Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t (ha j i)

theorem EntryDeriv.trace {A : ℝ → Op n} {X : Op n} {t : ℝ} (ha : EntryDeriv A X t) :
    HasDerivAt (fun s => Matrix.trace (A s)) (Matrix.trace X) t := by
  simp only [Matrix.trace, Matrix.diag_apply]
  exact HasDerivAt.sum (fun k _ => ha k k)

theorem projection_trace_deriv {P H : ℝ → Op n} {Q B : Op n} {t : ℝ}
    (hp : EntryDeriv P Q t) (hh : EntryDeriv H B t)
    (hi : ∀ᶠ s in 𝓝 t, P s * P s = P s) (hc : P t * H t = H t * P t) :
    HasDerivAt (fun s => Matrix.trace (P s * H s)) (Matrix.trace (P t * B)) t := by
  have ht : Q * P t + P t * Q = Q := by
    ext i j
    have h : HasDerivAt (fun s => (P s * P s) i j) (Q i j) t :=
      (hp i j).congr_of_eventuallyEq (hi.mono fun s hs => congrArg (fun L : Op n => L i j) hs)
    exact (hp.mul hp i j).unique h
  have h := (hp.mul hh).trace
  rw [Matrix.trace_add, tangent_trace _ _ _ hi.self_of_nhds ht hc, zero_add] at h
  exact h

/-- The literal U01 energy slope from derivatives of the original overlap.
The projection need only exist on a neighborhood of the evaluation time. -/
theorem link_cluster_deriv [NeZero n] (e : Link n) (g : ℝ → SU2) (U : Config n)
    (P : ℝ → Op n) (Q B : Op n) (t : ℝ)
    (hp : EntryDeriv P Q t)
    (hd : EntryDeriv (fun s => overlap (shiftLink e (g s) U)) B t)
    (hi : ∀ᶠ s in 𝓝 t, P s * P s = P s)
    (hc : let D := overlap (shiftLink e (g t) U)
          P t * (star D * D) = (star D * D) * P t) :
    HasDerivAt (fun s => clusterRead (shiftLink e (g s) U) (P s))
      ((Matrix.trace (P t * (star B * overlap (shiftLink e (g t) U) +
        star (overlap (shiftLink e (g t) U)) * B))).re / 4) t := by
  have h := projection_trace_deriv hp (hd.adjoint.mul hd) hi hc
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h).div_const 4

/-- A kernel projection has zero squared-height velocity in every direction.
This uses the actual kernel, with no choice of a basis. -/
theorem kernel_velocity (P D B : Op n) (hP : star P = P) (hD : D * P = 0) :
    (Matrix.trace (P * (star B * D + star D * B))).re / 4 = 0 := by
  have hd : P * star D = 0 := by
    simpa only [star_mul, hP, star_zero] using congrArg star hD
  rw [mul_add, ← mul_assoc, ← mul_assoc, hd, zero_mul, add_zero,
    Matrix.trace_mul_cycle, hD, zero_mul, Matrix.trace_zero]
  simp

end
end XuGap.Sprint25
#print axioms XuGap.Sprint25.tangent_trace
#print axioms XuGap.Sprint25.EntryDeriv.mul
#print axioms XuGap.Sprint25.EntryDeriv.adjoint
#print axioms XuGap.Sprint25.EntryDeriv.trace
#print axioms XuGap.Sprint25.projection_trace_deriv
#print axioms XuGap.Sprint25.link_cluster_deriv
#print axioms XuGap.Sprint25.kernel_velocity
