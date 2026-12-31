import Exterior
import GapFromTarget.Dictionary.Data
noncomputable section
open Complex MeasureTheory Filter Matrix GoT GoT.Theory
open Paper (Space Field IsChargeSequence)
open TargetReconstruction (Ops Wightman Regular ChargeLaws TargetLabels unit current)
open LatticeGap LatticeDag.Action
open scoped Topology InnerProductSpace SchwartzMap ContDiff ComplexConjugate

namespace GapFromTarget.Dictionary.Sector

/-- Use a bump with inner radius r already at scale zero. -/
theorem one_profile {τ r : ℝ} (hr : 0 < r) (η : ℝ → ℝ)
    (sm : ContDiff ℝ ∞ η) (cs : HasCompactSupport η) (sl : tsupport η ⊆ Set.Icc (-τ) τ)
    (n : (∫ t, η t) = 1) :
    ∃ g : ℕ → Test, IsChargeSequence (fun R => pull (g R)) ∧
      (∀ R x, pull (g R) x = conj (pull (g R) x)) ∧
      (∀ R, HasCompactSupport (g R)) ∧
      (∀ R x, τ < |x 0| → g R x = 0) ∧
      (∀ R x, spaceSq x ≤ r ^ 2 → g R x = (η (x 0) : ℂ)) := by
  let b : ContDiffBump (0 : Fin 3 → ℝ) := ⟨r,r+1,hr,by linarith⟩
  let p (R : ℕ) (x : E4) (k : Fin 3) := -x k.succ / ((R : ℝ)+1)
  let f (R : ℕ) (x : E4) : ℂ := ↑(η (x 0) * b (p R x))
  have smooth (R : ℕ) : ContDiff ℝ ∞ (f R) := by
    have a : ContDiff ℝ ∞ (fun x : E4 => η (x 0)) := sm.comp (by fun_prop)
    have c : ContDiff ℝ ∞ (fun x : E4 => b (p R x)) :=
      b.contDiff.comp (by unfold p; fun_prop)
    exact ofRealCLM.contDiff.comp (a.mul c)
  have compact (R : ℕ) : HasCompactSupport (f R) := by
    let q (u : ℝ × (Fin 3 → ℝ)) : E4 :=
      WithLp.toLp 2 ![u.1,-u.2 0 * (R+1),-u.2 1 * (R+1),-u.2 2 * (R+1)]
    have qc : Continuous q := by
      unfold q
      apply Continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ))
      apply continuous_pi
      intro i
      fin_cases i <;> simp <;> fun_prop
    have K := (cs.isCompact.prod b.hasCompactSupport.isCompact).image qc
    refine K.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ K.isClosed)
    intro x hx
    change f R x ≠ 0 at hx
    refine ⟨(x 0,p R x), ⟨subset_closure ?_,subset_closure ?_⟩,?_⟩
    · change η (x 0) ≠ 0
      intro e; exact hx (by simp [f,e])
    · change b (p R x) ≠ 0
      intro e; exact hx (by simp [f,e])
    · have pos : (R : ℝ) + 1 ≠ 0 := by positivity
      ext i; fin_cases i <;> simp [q,p,div_mul_cancel₀ _ pos]
  let g (R : ℕ) : Test := (compact R).toSchwartzMap (smooth R)
  have e (R : ℕ) (x : E4) : g R x = f R x := rfl
  refine ⟨g, ⟨η,b,cs,n,b.eventuallyEq_one,b.hasCompactSupport,?_⟩,?_,compact,?_,?_⟩
  · intro R x
    obtain ⟨u,rfl⟩ := pt.surjective x
    rw [pt_apply,pull_apply,e]
    have eq : (fun i : Fin 3 => point u i.castSucc / ((R : ℝ)+1)) = p R u := by
      funext i; fin_cases i <;> rfl
    rw [eq]
    simp [point,f]
  · intro R x
    obtain ⟨u,rfl⟩ := pt.surjective x
    rw [pt_apply,pull_apply,e]
    simp [f]
  · intro R x t
    have z : η (x 0) = 0 := by
      by_contra nz
      exact (not_le.mpr t) (abs_le.mpr (sl (subset_closure (show x 0 ∈ Function.support η from nz))))
    simp [e,f,z]
  · intro R x hx
    have c : b (p R x) = 1 := by
      apply b.one_of_mem_closedBall
      rw [Metric.mem_closedBall, dist_zero_right]
      apply (pi_norm_le_iff_of_nonneg hr.le).mpr
      intro k
      have u : x k.succ ^ 2 ≤ r ^ 2 :=
        (Finset.single_le_sum (f := fun i : Fin 3 => x i.succ ^ 2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ k)).trans hx
      have v : |x k.succ| ≤ r := by nlinarith [sq_abs (x k.succ)]
      simp only [p, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (show 0 < (R : ℝ)+1 by positivity)]
      change _ ≤ r
      exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [(Nat.cast_nonneg (α := ℝ) R)])
    simp [e,f,c]

end GapFromTarget.Dictionary.Sector
