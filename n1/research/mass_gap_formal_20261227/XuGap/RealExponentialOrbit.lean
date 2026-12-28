import XuGap.PointAxisLift

/-!
# Finite exponential orbits of the point representation split into genuine weights
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem exp_coefficients (s : Finset ℝ) (a : ℝ → V)
    (h : ∀ t : ℝ, ∑ k ∈ s, (Real.exp (t*k) : ℂ) • a k = 0) :
    ∀ k ∈ s, a k = 0 := by
  classical
  induction s using Finset.induction_on generalizing a with
  | empty => simp
  | @insert i s hi ih =>
    let b : ℝ → V := fun k => ((Real.exp k : ℂ) - Real.exp i) • a k
    have r (t : ℝ) : ∑ k ∈ s, (Real.exp (t*k) : ℂ) • b k = 0 := by
      have f (k : ℝ) : (Real.exp (t*k) : ℂ) • b k =
          (Real.exp ((t+1)*k) : ℂ) • a k -
          (Real.exp i : ℂ) • (Real.exp (t*k) : ℂ) • a k := by
        rw [add_mul,one_mul,Real.exp_add,Complex.ofReal_mul]
        simp only [b,smul_sub,smul_smul,sub_smul,mul_sub,mul_comm (Real.exp i : ℂ)]
      have p := h (t+1)
      have q := h t
      rw [Finset.sum_insert hi,add_mul,one_mul,Real.exp_add,Complex.ofReal_mul] at p
      rw [Finset.sum_insert hi] at q
      simp_rw [f]
      rw [Finset.sum_sub_distrib,← Finset.smul_sum]
      linear_combination (norm := module) p - (Real.exp i : ℂ) • q
    have ha (k : ℝ) (hk : k ∈ s) : a k = 0 := by
      have ne : (Real.exp k : ℂ) - Real.exp i ≠ 0 :=
        sub_ne_zero.mpr fun he => hi (Real.exp_injective (Complex.ofReal_injective he) ▸ hk)
      exact (smul_eq_zero.mp (ih b r k hk)).resolve_left ne
    have hi' := h 0
    rw [Finset.sum_insert hi,Finset.sum_eq_zero fun k hk => by rw [ha k hk,smul_zero]] at hi'
    simp only [Finset.mem_insert]
    rintro k (rfl|hk)
    · simpa using hi'
    exact ha k hk

theorem orbit_weights (U : ℝ → Module.End ℂ V)
    (e : ∀ v, U 0 v = v) (h : ∀ t r v, U t (U r v) = U (t+r) v)
    (v : V) (s : Finset ℝ) (a : ℝ → V)
    (p : ∀ r, U r v = ∑ k ∈ s, (Real.exp (r*k) : ℂ) • a k) :
    v = ∑ k ∈ s, a k ∧ ∀ k ∈ s, ∀ t, U t (a k) = (Real.exp (t*k) : ℂ) • a k := by
  refine ⟨by simpa only [e,zero_mul,Real.exp_zero,Complex.ofReal_one,one_smul] using p 0,?_⟩
  intro k hk t
  apply sub_eq_zero.mp
  refine exp_coefficients s (fun j => U t (a j) - (Real.exp (t*j) : ℂ) • a j) ?_ k hk
  intro r
  have d := h t r v
  rw [p,p,map_sum] at d
  simp only [map_smul,add_mul,Real.exp_add,Complex.ofReal_mul] at d
  simp only [smul_sub,Finset.sum_sub_distrib,smul_smul,d,mul_comm (Real.exp (r*_) : ℂ),sub_self]

#print axioms XuGap.exp_coefficients
#print axioms XuGap.orbit_weights

end XuGap
