import LocalBounds.SlotPowers
/-! Uniqueness of a real exponential polynomial with coefficients
in an arbitrary complex vector space. The finite difference
argument is also used in the later RealExponentialOrbit module.
Here it is stated for the actual group-valued field action. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Matrix MatrixGroups
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {z : Z} {t : ℝ}
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem Compose.expansion_unique (s : Finset ℝ) (a : ℝ → V)
    (h : ∀ t : ℝ, (∑ k ∈ s, (Real.exp (t*k) : ℂ) • a k) = 0) :
    ∀ k ∈ s, a k = 0 := by
  classical
  induction s using Finset.induction_on generalizing a with
  | empty => simp
  | @insert i s hi ih =>
    let d := fun k : ℝ => ((Real.exp k : ℂ) - Real.exp i) • a k
    have zero (t : ℝ) : (∑ k ∈ s, (Real.exp (t*k) : ℂ) • d k) = 0 := by
      have eq (k : ℝ) : (Real.exp (t*k) : ℂ) • d k =
          (Real.exp ((1+t)*k) : ℂ) • a k -
            (Real.exp i : ℂ) • (Real.exp (t*k) : ℂ) • a k := by
        simp only [d,smul_smul,add_mul,one_mul,Real.exp_add,Complex.ofReal_mul,← sub_smul]
        congr 1
        ring
      have e : (∑ k ∈ insert i s, (Real.exp (t*k) : ℂ) • d k) = 0 := by
        simp_rw [eq]
        rw [Finset.sum_sub_distrib,← Finset.smul_sum,h,h,smul_zero,sub_zero]
      simpa only [Finset.sum_insert hi,show d i = 0 by simp [d],smul_zero,zero_add] using e
    have rem (k : ℝ) (hk : k ∈ s) : a k = 0 := by
      have hn : (Real.exp k : ℂ) - Real.exp i ≠ 0 := by
        intro he
        exact hi (Real.exp_injective (Complex.ofReal_injective (sub_eq_zero.mp he)) ▸ hk)
      exact (smul_eq_zero.mp (ih d zero k hk)).resolve_left hn
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl|hk
    · have e := h 0
      rw [Finset.sum_insert hi,Finset.sum_eq_zero fun j hj => by rw [rem j hj,smul_zero]] at e
      simpa using e
    · exact rem k hk

theorem Compose.expansion_spectrum (A : SL2 →* (V ≃ₗ[ℂ] V))
    {δ : ℝ → SL2} (h0 : δ 0 = 1) (add : ∀ t u, δ (t+u) = δ t * δ u)
    (x : V) (s : Finset ℝ) (a : ℝ → V)
    (h : ∀ t, A (δ t) x = ∑ k ∈ s, (Real.exp (t*k) : ℂ) • a k) :
    x = ∑ k ∈ s, a k ∧ ∀ k ∈ s, ∀ t, A (δ t) (a k) = (Real.exp (t*k) : ℂ) • a k := by
  refine ⟨by simpa [h0] using h 0,?_⟩
  intro i hi t
  refine sub_eq_zero.mp (expansion_unique s (fun k =>
    A (δ t) (a k) - (Real.exp (t*k) : ℂ) • a k) ?_ i hi)
  intro u
  simp only [smul_sub,Finset.sum_sub_distrib,← map_smul,← map_sum,← h]
  rw [← LinearEquiv.mul_apply,← map_mul,← add,h]
  apply sub_eq_zero.mpr
  apply Finset.sum_congr rfl
  intro k _
  rw [add_mul,Real.exp_add,Complex.ofReal_mul,smul_smul,mul_comm]

#print axioms XuGap.Compose.expansion_unique
#print axioms XuGap.Compose.expansion_spectrum
end XuGap
