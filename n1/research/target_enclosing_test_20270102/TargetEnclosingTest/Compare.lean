import TargetEnclosingTest.Partials

/-! Integrate a moving estimate with a one-sided comparison barrier, without assuming that the choice of enclosing test varies smoothly. -/

namespace TargetEnclosingTest
noncomputable section
open GoT Filter Topology
open scoped SchwartzMap LineDeriv ContDiff
local notation "I4" => Fin 4
local notation "Tst" => GoT.Test
def primitive (M : ℕ) (D g s : ℝ) : ℝ :=
  D / M / g^M - D / M / (g+s)^M

theorem primitive_deriv {M : ℕ} (h : 0 < M) (D : ℝ) {g s : ℝ}
    (b : 0 < g) (p : 0 ≤ s) :
    HasDerivAt (primitive M D g) (D/(g+s)^(M+1)) s := by
  have a : 0 < g + s := by positivity
  have e := (hasDerivAt_id' s).const_add g
  have z := ((((e.fun_pow M).inv (by positivity)).const_mul (D/M)).const_sub (D/M/g^M))
  simp only [Pi.inv_def,← div_eq_mul_inv] at z
  unfold primitive
  convert z using 1 <;> try rfl
  have q : (0:ℝ) < M := by exact_mod_cast h
  rw [pow_succ,show (g+s)^M = (g+s)^(M-1)*(g+s) from
    by rw [← pow_succ,Nat.sub_add_cancel h]]
  field_simp

theorem move_estimate {M : ℕ} {D g : ℝ} (h : 0 < M) (p : 0 < g)
    {F : ℝ → ℂ} (l : ∀ t : ℝ, 0 ≤ t → ∃ z, HasDerivAt F z t ∧ ‖z‖ ≤ D/(g+t)^(M+1))
    {s : ℝ} (a : 0 ≤ s) : ‖F s - F 0‖ ≤ primitive M D g s := by
  have r (t : ℝ) (b : 0 ≤ t) : HasDerivAt (fun u => F u - F 0) (deriv F t) t := by
    obtain ⟨z,k,_⟩ := l t b
    rw [k.deriv]
    exact k.sub_const _
  have d (t : ℝ) (b : 0 ≤ t) := primitive_deriv h D p b
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := 0) (b := s)
    (f := fun u => F u - F 0) (f' := deriv F)
    (B := primitive M D g) (B' := fun t => D/(g+t)^(M+1))
    (fun t b => (r t b.1).continuousAt.continuousWithinAt)
    (fun t b => (r t b.1).hasDerivWithinAt)
    (by simp [primitive]) (fun t b => (d t b.1).continuousAt.continuousWithinAt)
    (fun t b => (d t b.1).hasDerivWithinAt)
    (fun t b => by obtain ⟨z,k,e⟩ := l t b.1;rw [k.deriv];exact e) ⟨a,le_rfl⟩

theorem cluster_estimate {M : ℕ} {D g : ℝ} (h : 0 < M) (p : 0 < g) (q : 0 ≤ D)
    {F : ℝ → ℂ} (l : ∀ t : ℝ, 0 ≤ t → ∃ z, HasDerivAt F z t ∧ ‖z‖ ≤ D/(g+t)^(M+1))
    {u : ℂ} (k : Tendsto F atTop (𝓝 u)) : ‖F 0 - u‖ ≤ D / M / g^M := by
  rw [norm_sub_rev]
  refine le_of_tendsto (k.sub_const (F 0)).norm ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with s b
  exact (move_estimate h p l b).trans (sub_le_self _ (by positivity))

end
end TargetEnclosingTest

#print axioms TargetEnclosingTest.primitive
#print axioms TargetEnclosingTest.primitive_deriv
#print axioms TargetEnclosingTest.move_estimate
#print axioms TargetEnclosingTest.cluster_estimate
