import ExactContacts.CommonShell

/-!
# From a volume-exponential tilt to a uniform exponential moment
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeGap LatticeGap.Xi ExactContacts.Marked ExactContacts.Radial
namespace ExactContacts.Curvature

variable {n : ℕ} [NeZero n] {β t c C : ℝ}

attribute [local instance] linkProb
variable {x y D : ℝ} {V : ℕ}

theorem root_cost (a : 1 ≤ D) (p : 0 < V) (x : ℝ) :
    Real.exp x ≤ D + (D / D^V) * Real.exp ((V:ℝ)*x) := by
  have d := zero_lt_one.trans_le a
  rw [Real.exp_nat_mul]
  rcases le_total (Real.exp x) D with h|h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  have w := le_self_pow₀ ((one_le_div d).mpr h) p.ne'
  apply le_add_of_nonneg_of_le d.le
  refine le_trans (le_of_eq (show Real.exp x = D*(Real.exp x/D) by field_simp)) ?_
  exact (mul_le_mul_of_nonneg_left w d.le).trans_eq (by rw [div_pow]; ring)

def perSite (P : Bool) (β : ℝ) (U : Config n) :=
  β * deficit P U / (2*(n:ℝ)^4)

theorem perSite_nonneg (P : Bool) (w : 0 ≤ β) (U : Config n) :
    0 ≤ perSite P β U := div_nonneg (mul_nonneg w (deficit_nonneg _ _)) (by positivity)

theorem perSite_continuous (P : Bool) (β : ℝ) : Continuous (perSite (n:=n) P β) :=
  (continuous_const.mul (deficit_continuous _)).div_const _

theorem exp_int (P : Bool) (t : ℝ) {F : Config n → ℝ} (u : Continuous F) :
    Integrable (fun U => Real.exp (t*deficit P U)*F U) (linkMeasure n) :=
  (((continuous_const.mul (deficit_continuous _)).rexp).mul u).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem root_moment (P : Bool) (a : 1 ≤ D) {F : Config n → ℝ} (u : Continuous F)
    (w : ∀ U, 0 ≤ F U)
    (m : (∫ U, Real.exp (β/2*deficit P U)*F U ∂linkMeasure n) ≤
      D^(n^4)*(∫ U, F U ∂linkMeasure n)) :
    (∫ U, Real.exp (perSite P β U)*F U ∂linkMeasure n) ≤
      2*D*(∫ U, F U ∂linkMeasure n) := by
  have d := zero_lt_one.trans_le a
  have j : 0 < n := NeZero.pos _
  have f : Integrable F (linkMeasure n) :=
    u.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have v := exp_int P (β/2) u
  apply (integral_mono_of_nonneg (.of_forall (fun U =>
    mul_nonneg (Real.exp_pos (perSite P β U)).le (w U)))
    ((f.const_mul D).add (v.const_mul (D/D^(n^4)))) ?_).trans
  · simp only [Pi.add_apply]
    rw [integral_add (f.const_mul D) (v.const_mul _),integral_const_mul,integral_const_mul]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left m
      (by positivity : 0 ≤ D/D^(n^4)))).trans_eq (by field_simp; ring)
  refine .of_forall fun U => ?_
  have t := root_cost a (pow_pos j 4) (perSite P β U)
  rw [show ((n^4:ℕ):ℝ)*perSite P β U = β/2*deficit P U by
    rw [perSite]; push_cast; field_simp; ring] at t
  exact (mul_le_mul_of_nonneg_right t (w U)).trans_eq (by rw [add_mul,mul_assoc]; rfl)

end ExactContacts.Curvature
