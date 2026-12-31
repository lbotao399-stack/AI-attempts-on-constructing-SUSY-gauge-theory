import TargetReconstruction.Rotation.TailSigns
import TargetReconstruction.Rotation.TailBox

/-! Covariance of a stress tensor insertion under a diagonal right angle. -/

namespace TargetReconstruction.Rotation.Tail
open Matrix Complex MeasureTheory Paper
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {o : Ops V} {G : Points V} {T : Fin 4 → Fin 4 → V}
  {S : Fin 4 → Fin 4 → V → V} {n : Fin 4 → Fin 4 → V → ℂ}
  {Γ : Finset Lift} {k : ℕ} {x : Fin k → Space} {r : ℝ}

lemma invol {s : Fin 4 → ℝ} (hs : Signs s) : Function.Involutive (turn s) := by
  intro p
  ext i
  rcases hs i with h | h <;> simp [turn, h]

lemma turn_abs {s : Fin 4 → ℝ} (hs : Signs s) (p : Space) (i : Fin 4) :
    |turn s p i| = |p i| := by
  rcases hs i with h | h <;> simp [turn, h]

lemma separate (hx : Function.Injective x) (hr : ∀ i μ, |x i μ| < r)
    {p : Space} {κ : Fin 4} (hp : |p κ| = r) :
    Function.Injective (Fin.cons p x : Fin (k+1) → Space) := by
  refine Fin.cons_injective_iff.mpr ⟨?_, hx⟩
  rintro ⟨i,rfl⟩
  exact (hr i κ).ne hp

private lemma right {q : Lift} (hg : IsSigns Γ) (hq : q ∈ Γ) :
    RightAngle q.1.1 q.1.2 := by
  obtain ⟨hs,a,b,t⟩ := (hg q).mp hq
  refine ⟨a,b,diagonal q.2,t,fun i j => ?_⟩
  by_cases h : i = j
  · subst j
    exact Or.inr (by rw [diagonal_apply_eq]; exact hs i)
  · exact Or.inl (diagonal_apply_ne _ h)

private lemma tensor_sum (s : Fin 4 → ℝ) (T : Fin 4 → Fin 4 → V) (μ ν : Fin 4) :
    (∑ i, ∑ j, ((diagonal s i μ * diagonal s j ν : ℝ) : ℂ) • T i j) =
      ((s μ * s ν : ℝ) : ℂ) • T μ ν := by
  rw [Finset.sum_eq_single μ]
  · rw [Finset.sum_eq_single ν]
    · simp
    · intro j _ hj
      simp [diagonal_apply_ne _ hj]
    · simp
  · intro i _ hi
    simp [diagonal_apply_ne _ hi]
  · simp

lemma first_null {y : Fin (k+1) → Space} (hy : Function.Injective y)
    {v w : V} (h : IsNull G (v-w)) (u : Fin k → V) :
    G (k+1) y (Fin.cons v u) = G (k+1) y (Fin.cons w u) := by
  have a := h (k+1) 0 (Fin.cons v u) y hy
  rw [MultilinearMap.map_update_sub, Fin.update_cons_zero, Fin.update_cons_zero] at a
  exact sub_eq_zero.mp a

private lemma first_smul (G : Points V) (y : Fin (k+1) → Space) (v : V) (u : Fin k → V)
    (a : ℂ) : G (k+1) y (Fin.cons (a • v) u) = a * G (k+1) y (Fin.cons v u) := by
  have e := (G (k+1) y).map_update_smul (Fin.cons v u) 0 a v
  rw [Fin.update_cons_zero, Fin.update_cons_zero] at e
  exact e

set_option maxHeartbeats 650000 in
lemma covariance (ha : RightAngles o G) (hl : StressLaws o G T S n)
    (hg : IsSigns Γ) {q : Lift} (hq : q ∈ Γ) {p : Space}
    (hp : Function.Injective (Fin.cons (turn q.2 p) x : Fin (k+1) → Space))
    (u : Fin k → V) (μ ν : Fin 4) :
    G (k+1) (Fin.cons p (turn q.2 ∘ x)) (Fin.cons (T μ ν) (fun j => o.rot q.1 (u j))) =
      ((q.2 μ * q.2 ν : ℝ) : ℂ) *
        G (k+1) (Fin.cons (turn q.2 p) x) (Fin.cons (T μ ν) u) := by
  obtain ⟨hs,_,_,ht⟩ := (hg q).mp hq
  have ht' (y : Space) : quaternion (turn q.2 y) = q.1.1.val * quaternion y * q.1.2.valᵀ := by
    rw [← ht]
    congr 1
    ext i
    exact (mulVec_diagonal q.2 y.ofLp i).symm
  have hy : (Fin.cons p (turn q.2 ∘ x) : Fin (k+1) → Space) =
      turn q.2 ∘ (Fin.cons (turn q.2 p) x) := by
    funext i
    cases i using Fin.cases <;> simp [invol hs p]
  have hrot := ha.rotation (k+1) q.1.1 q.1.2 (right hg hq) _
    (turn q.2 ∘ (Fin.cons (turn q.2 p) x)) hp
    (fun j => ht' ((Fin.cons (turn q.2 p) x : Fin (k+1) → Space) j)) (Fin.cons (T μ ν) u)
  have hw : (fun j : Fin (k+1) => o.rot q.1 ((Fin.cons (T μ ν) u : Fin (k+1) → V) j)) =
      Fin.cons (o.rot q.1 (T μ ν)) (fun j => o.rot q.1 (u j)) := by
    funext j
    cases j using Fin.cases <;> simp
  have hn := hl.tensor _ _ _ (right hg hq) ht μ ν
  rw [tensor_sum] at hn
  rw [hy, ← hrot, hw, first_null ((invol hs).injective.comp hp) hn, first_smul]
  rw [← mul_assoc, ← sq, ← Complex.ofReal_pow, mul_pow,
    sq_eq_one_iff.mpr (hs μ), sq_eq_one_iff.mpr (hs ν)]
  simp

end
end TargetReconstruction.Rotation.Tail
