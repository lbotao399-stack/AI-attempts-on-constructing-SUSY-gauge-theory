import Mathlib.Analysis.Calculus.Deriv.Slope
import NativeCAR432
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.NormNum

/-! Source-derived pure Flow port: exact corrected layer and arbitrary endcap
real Tested positivity, without the surrounding physical gauge graph. -/
/-! A telescoping estimate that does not assume the two steps commute. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
variable {A : Type} [NormedRing A] [NormOneClass A]


theorem power_bound {P Q : A} {b : ℝ} (hb : 1 ≤ b) (hp : ‖P‖ ≤ b) (hq : ‖Q‖ ≤ b)
    (m : ℕ) : ‖P ^ m - Q ^ m‖ ≤ b ^ m * (m : ℝ) * ‖P - Q‖ := by
  have hn : 0 ≤ b := zero_le_one.trans hb
  induction m with
  | zero => simp
  | succ m ih =>
    have hu : ‖Q ^ m‖ ≤ b ^ m :=
      (norm_pow_le Q m).trans (pow_le_pow_left₀ (norm_nonneg _) hq m)
    have E : P ^ (m+1) - Q ^ (m+1) = (P - Q) * Q ^ m + P * (P ^ m - Q ^ m) := by
      rw [pow_succ',pow_succ',sub_mul,mul_sub]
      abel
    rw [E]
    calc
      _ ≤ ‖P - Q‖ * ‖Q ^ m‖ + ‖P‖ * ‖P ^ m - Q ^ m‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ ‖P - Q‖ * (b ^ m * b) + b * (b ^ m * (m : ℝ) * ‖P - Q‖) :=
        add_le_add (mul_le_mul_of_nonneg_left (hu.trans
          (le_mul_of_one_le_right (pow_nonneg hn m) hb)) (norm_nonneg _))
          (mul_le_mul hp ih (norm_nonneg _) hn)
      _ = _ := by push_cast; ring

#print axioms TwistedVacuum.power_bound

end TwistedVacuum
end

/-! A common bound for small steps whose rescaled increments converge. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
variable {A : Type} [NormedRing A] [NormOneClass A]
variable [NormedAlgebra ℝ A] [CompleteSpace A]


def speed (P : ℕ → A) (n : ℕ) : A := (n : ℝ) • (P n - 1)

omit [CompleteSpace A] in
theorem eventual_bound {P : ℕ → A} {B : A} (h : Tendsto (speed P) atTop (𝓝 B)) :
    ∀ᶠ n in atTop, ‖P n‖ ≤ Real.exp ((‖B‖ + 1) / (n : ℝ)) := by
  filter_upwards [h.norm.eventually (gt_mem_nhds (lt_add_one ‖B‖)),
    eventually_gt_atTop (0 : ℕ)] with n hn hp
  have hp' : (0 : ℝ) < n := by exact_mod_cast hp
  simp only [speed,norm_smul,Real.norm_of_nonneg hp'.le] at hn
  have h₁ : ‖P n - 1‖ ≤ (‖B‖ + 1) / (n : ℝ) := (le_div_iff₀ hp').mpr (by rw [mul_comm]; exact hn.le)
  apply le_trans _ (Real.add_one_le_exp _)
  calc
    ‖P n‖ = ‖P n - 1 + 1‖ := by rw [sub_add_cancel]
    _ ≤ ‖P n - 1‖ + ‖(1 : A)‖ := norm_add_le _ _
    _ ≤ _ := by rw [norm_one]; exact add_le_add h₁ le_rfl

#print axioms TwistedVacuum.speed
#print axioms TwistedVacuum.eventual_bound

end TwistedVacuum
end

/-! The same infinitesimal increment gives asymptotically equal powers. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
variable {A : Type} [NormedRing A] [NormOneClass A]
variable [NormedAlgebra ℝ A]


theorem bounded_power {P Q : ℕ → A} {B : A} (hP : Tendsto (speed P) atTop (𝓝 B))
    (hQ : Tendsto (speed Q) atTop (𝓝 B)) :
    ∀ᶠ n in atTop, ‖P n ^ n - Q n ^ n‖ ≤ Real.exp (‖B‖ + 1) * ‖speed P n - speed Q n‖ := by
  filter_upwards [eventual_bound hP, eventual_bound hQ, eventually_gt_atTop (0 : ℕ)]
    with n hp hq hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hb : 1 ≤ Real.exp ((‖B‖ + 1) / (n : ℝ)) := Real.one_le_exp (by positivity)
  have h := power_bound hb hp hq n
  rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hn'.ne'] at h
  unfold speed
  rw [← smul_sub, sub_sub_sub_cancel_right,norm_smul,Real.norm_of_nonneg hn'.le, ← mul_assoc]
  exact h

theorem same_powers {P Q : ℕ → A} {B : A} (hP : Tendsto (speed P) atTop (𝓝 B))
    (hQ : Tendsto (speed Q) atTop (𝓝 B)) :
    Tendsto (fun n => P n ^ n - Q n ^ n) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := (hP.sub hQ).norm.const_mul (Real.exp (‖B‖ + 1))
  rw [sub_self,norm_zero,mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds h (Eventually.of_forall fun _ => norm_nonneg _) (bounded_power hP hQ)

#print axioms TwistedVacuum.bounded_power
#print axioms TwistedVacuum.same_powers

end TwistedVacuum
end

/-! Identification of the limiting power with the norm-convergent operator exponential. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
variable {A : Type} [NormedRing A] [NormOneClass A]
variable [NormedAlgebra ℝ A] [CompleteSpace A]


def exactStep (B : A) (n : ℕ) : A := NormedSpace.exp ((n : ℝ)⁻¹ • B)

omit [NormOneClass A] in
theorem step_limit (B : A) : Tendsto (speed (exactStep B)) atTop (𝓝 B) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact inv_ne_zero (by positivity)
  have e := (hasDerivAt_exp_smul_const B (0 : ℝ)).tendsto_slope_zero.comp h
  change Tendsto (fun n : ℕ => (n : ℝ) • (NormedSpace.exp ((n : ℝ)⁻¹ • B) - 1)) atTop (𝓝 B)
  simpa only [Function.comp_def,inv_inv,zero_add,zero_smul,
    NormedSpace.exp_zero,one_mul] using e

omit [NormOneClass A] in
theorem exact_power (B : A) {n : ℕ} (hn : 0 < n) : exactStep B n ^ n = NormedSpace.exp B := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  unfold exactStep
  rw [← NormedSpace.exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
    mul_inv_cancel₀ (by positivity),one_smul]

theorem generated {P : ℕ → A} {B : A} (h : Tendsto (speed P) atTop (𝓝 B)) :
    Tendsto (fun n => P n ^ n) atTop (𝓝 (NormedSpace.exp B)) := by
  have e : Tendsto (fun n => exactStep B n ^ n) atTop (𝓝 (NormedSpace.exp B)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (exact_power _ hn).symm
  simpa only [zero_add,sub_add_cancel] using (same_powers h (step_limit B)).add e

#print axioms TwistedVacuum.exactStep
#print axioms TwistedVacuum.step_limit
#print axioms TwistedVacuum.exact_power
#print axioms TwistedVacuum.generated

end TwistedVacuum
end

/-! A quadratic correction is allowed in the product formula. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
variable {A : Type} [NormedRing A] [NormOneClass A]
variable [NormedAlgebra ℝ A] [CompleteSpace A]


def corrected (B C : A) (n : ℕ) : A :=
  1 + (n : ℝ)⁻¹ • (B + (n : ℝ)⁻¹ • C)

theorem corrected_limit (B C : A) :
    Tendsto (fun n => corrected B C n ^ n) atTop (𝓝 (NormedSpace.exp B)) := by
  apply generated
  have ht : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h : Tendsto (fun n : ℕ => B + (n : ℝ)⁻¹ • C) atTop (𝓝 B) := by
    simpa only [zero_smul,add_zero] using (ht.smul_const C).const_add B
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simp only [speed,corrected,add_sub_cancel_left,smul_smul,mul_inv_cancel₀
    (show (n : ℝ) ≠ 0 by positivity),one_smul]

#print axioms TwistedVacuum.corrected
#print axioms TwistedVacuum.corrected_limit

end TwistedVacuum
end

/-! Real operator exponentials in their norm topology. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
variable {A : Type} [NormedRing A] [NormOneClass A]
variable [NormedAlgebra ℝ A] [CompleteSpace A]


def exponential (B : A) := NormedSpace.exp B

theorem exponential_limit (B C : A) :
    Tendsto (fun n => corrected B C n ^ n) atTop (𝓝 (exponential B)) := corrected_limit B C

#print axioms TwistedVacuum.exponential
#print axioms TwistedVacuum.exponential_limit

end TwistedVacuum
end

/-! Positive quadratic forms and the Schur multipliers used on a cut. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped ComplexConjugate
variable {ι : Type} [Fintype ι] {A B : ι → ι → ℝ}


def form (A : ι → ι → ℝ) (c : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, (c i * c j) * A i j

def Positive (A : ι → ι → ℝ) : Prop := ∀ c, 0 ≤ form A c

def Multiplier (A : ι → ι → ℝ) : Prop :=
  ∀ B, Positive B → Positive (fun i j => A i j * B i j)

theorem ones : Positive (fun _ _ : ι => (1 : ℝ)) := by
  intro c
  simpa [form, pow_two, Finset.sum_mul_sum] using sq_nonneg (∑ i, c i)

theorem Multiplier.positive (a : Multiplier A) : Positive A := by
  simpa using a _ ones

theorem rankOne (x : ι → ℝ) : Multiplier (fun i j => x i * x j) := by
  intro C h c
  convert h (fun i => x i * c i) using 1
  unfold form
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem constant {x : ℝ} (hx : 0 ≤ x) : Multiplier (fun _ _ : ι => x) := by
  simpa [← pow_two, Real.sq_sqrt hx] using rankOne (fun _ : ι => Real.sqrt x)

theorem Multiplier.add (a : Multiplier A) (b : Multiplier B) :
    Multiplier (fun i j => A i j + B i j) := by
  intro C h c
  simpa only [form,add_mul,mul_add,Finset.sum_add_distrib] using add_nonneg (a _ h c) (b _ h c)

theorem Multiplier.mul (a : Multiplier A) (b : Multiplier B) :
    Multiplier (fun i j => A i j * B i j) := by
  intro C h
  simpa only [mul_assoc] using a _ (b C h)

theorem Multiplier.pow (a : Multiplier A) (n : ℕ) :
    Multiplier (fun i j => A i j ^ n) := by
  induction n with
  | zero => simpa using (constant (ι := ι) (x := 1) zero_le_one)
  | succ n ih => simpa only [pow_succ] using ih.mul a

theorem multiplier_sum {κ : Type} (s : Finset κ) (x : κ → ι → ι → ℝ)
    (h : ∀ k ∈ s, Multiplier (x k)) : Multiplier (fun i j => ∑ k ∈ s, x k i j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (constant (ι := ι) (x := 0) le_rfl)
  | @insert k t hk ih =>
    simpa only [Finset.sum_insert hk] using
      (h k (Finset.mem_insert_self k t)).add (ih fun r hr => h r (Finset.mem_insert_of_mem hr))

theorem multiplier_prod {κ : Type} (s : Finset κ) (x : κ → ι → ι → ℝ)
    (h : ∀ k ∈ s, Multiplier (x k)) : Multiplier (fun i j => ∏ k ∈ s, x k i j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (constant (ι := ι) (x := 1) zero_le_one)
  | @insert k t hk ih =>
    simpa only [Finset.prod_insert hk] using
      (h k (Finset.mem_insert_self k t)).mul (ih fun r hr => h r (Finset.mem_insert_of_mem hr))

#print axioms TwistedVacuum.form
#print axioms TwistedVacuum.Positive
#print axioms TwistedVacuum.Multiplier
#print axioms TwistedVacuum.ones
#print axioms TwistedVacuum.Multiplier.positive
#print axioms TwistedVacuum.rankOne
#print axioms TwistedVacuum.constant
#print axioms TwistedVacuum.Multiplier.add
#print axioms TwistedVacuum.Multiplier.mul
#print axioms TwistedVacuum.Multiplier.pow
#print axioms TwistedVacuum.multiplier_sum
#print axioms TwistedVacuum.multiplier_prod

end TwistedVacuum
end

/-! Entrywise convergence and the exponential, with no bound on the coupling. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped ComplexConjugate
variable {ι : Type} [Fintype ι] {A B : ι → ι → ℝ}


theorem tendsto_form (c : ι → ℝ) {K : ℕ → ι → ι → ℝ}
    (h : ∀ i j, Tendsto (fun n => K n i j) atTop (𝓝 (A i j))) :
    Tendsto (fun n => form (K n) c) atTop (𝓝 (form A c)) := by
  unfold form
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    tendsto_const_nhds.mul (h i j)

theorem multiplier_limit {K : ℕ → ι → ι → ℝ} (hK : ∀ n, Multiplier (K n))
    (h : ∀ i j, Tendsto (fun n => K n i j) atTop (𝓝 (A i j))) : Multiplier A := by
  intro C hc c
  apply ge_of_tendsto (tendsto_form c (K := fun n i j => K n i j * C i j)
      fun i j => (h i j).mul tendsto_const_nhds)
  exact Eventually.of_forall fun n => hK n _ hc c

theorem Multiplier.exp (h : Multiplier A) : Multiplier fun i j => Real.exp (A i j) := by
  let seq (k : ℕ) (i j : ι) : ℝ := A i j ^ k / k.factorial
  have p (k : ℕ) : Multiplier (seq k) := by
    unfold seq
    simp only [div_eq_mul_inv]
    exact (h.pow k).mul (constant (by positivity))
  apply multiplier_limit (K := fun n i j => ∑ k ∈ Finset.range n, seq k i j)
    (fun n => multiplier_sum _ seq fun k _ => p k)
  intro i j
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact (NormedSpace.expSeries_div_summable (A i j)).hasSum.tendsto_sum_nat

theorem Multiplier.scale (h : Multiplier A) {r : ℝ} (hr : 0 ≤ r) :
    Multiplier (fun i j => r * A i j) :=
  (constant hr).mul h

#print axioms TwistedVacuum.tendsto_form
#print axioms TwistedVacuum.multiplier_limit
#print axioms TwistedVacuum.Multiplier.exp
#print axioms TwistedVacuum.Multiplier.scale

end TwistedVacuum
end

/-! Real kernels tested on every finite list. Symmetry is retained separately. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
variable {Z : Type} {K L : Z → Z → ℝ}


structure Tested (K : Z → Z → ℝ) : Prop where
  swap : ∀ x y, K x y = K y x
  pos : ∀ {ι : Type} [Fintype ι] (x : ι → Z), Positive (fun i j => K (x i) (x j))

theorem Tested.add (h : Tested K) (k : Tested L) : Tested (fun x y => K x y + L x y) where
  swap x y := by rw [h.swap x y, k.swap x y]
  pos x c := by
    simpa only [form,mul_add,Finset.sum_add_distrib] using add_nonneg (h.pos x c) (k.pos x c)

theorem Tested.scale (h : Tested K) {a : ℝ} (ha : 0 ≤ a) :
    Tested (fun x y => a * K x y) where
  swap x y := by rw [h.swap x y]
  pos x := constant ha _ (h.pos x)

theorem tested_sum {ι : Type} (s : Finset ι) (M : ι → Z → Z → ℝ)
    (h : ∀ i, Tested (M i)) : Tested (fun x y => ∑ i ∈ s, M i x y) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, fun x c => by simp [form]⟩
  | @insert a t ha ih => simpa only [Finset.sum_insert ha] using (h a).add ih

theorem tested_limit {M : ℕ → Z → Z → ℝ} (h : ∀ n, Tested (M n))
    (ht : ∀ x y, Tendsto (fun n => M n x y) atTop (𝓝 (K x y))) : Tested K where
  swap x y := tendsto_nhds_unique (ht x y)
    ((ht y x).congr' (Eventually.of_forall fun n => (h n).swap y x))
  pos x c := ge_of_tendsto (tendsto_form c (K := fun n i j => M n (x i) (x j))
    fun i j => ht (x i) (x j)) (Eventually.of_forall fun n => (h n).pos x c)

theorem tested_re (f : Z → ℂ) : Tested (fun x y => (f x * star (f y)).re) := by
  simp only [Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im,mul_neg,sub_neg_eq_add]
  exact ⟨fun _ _ => by ring, fun x =>
    ((rankOne (fun i => (f (x i)).re)).add (rankOne (fun i => (f (x i)).im))).positive⟩

#print axioms TwistedVacuum.Tested
#print axioms TwistedVacuum.Tested.add
#print axioms TwistedVacuum.Tested.scale
#print axioms TwistedVacuum.tested_sum
#print axioms TwistedVacuum.tested_limit
#print axioms TwistedVacuum.tested_re

end TwistedVacuum
end

/-! Matrix kernels on the two halves and their real diagonal readings. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
variable {I Z : Type} [Fintype I]


def reading (Y : Z → Z → Mat I) (L : Z → Mat I) (i : I) (x y : Z) : ℝ :=
  (both (L x) (L y) (Y x y) i i).re

def Squares (Y : Z → Z → Mat I) : Prop :=
  ∀ L i, Tested (reading Y L i)

theorem column (U : Z → Mat I) (i : I) :
    Tested (fun x y => ((U x * (U y)ᴴ) i i).re) := by
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.re_sum]
  exact tested_sum _ (fun k x y => (U x i k * star (U y i k)).re)
    (fun k => tested_re (fun x => U x i k))

theorem square_kernel (U : Z → Mat I) : Squares (fun x y => U x * (U y)ᴴ) := by
  intro L i
  unfold reading
  simpa only [both_apply,Matrix.conjTranspose_mul,Matrix.mul_assoc] using
    column (fun x => L x * U x) i

#print axioms TwistedVacuum.reading
#print axioms TwistedVacuum.Squares
#print axioms TwistedVacuum.column
#print axioms TwistedVacuum.square_kernel

end TwistedVacuum
end

/-! Common left actions, sums, positive multiples and limits preserve the tests. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
variable {I Z : Type} [Fintype I]
variable {U V : Z → Z → Mat I}


theorem Squares.both (h : Squares U) (R : Z → Mat I) :
    Squares (fun x y => TwistedVacuum.both (R x) (R y) (U x y)) := by
  intro L i
  have t := h (fun x => L x * R x) i
  unfold reading at *
  simp only [combine]
  exact t

theorem Squares.add (h : Squares U) (g : Squares V) : Squares (fun x y => U x y + V x y) := by
  intro L i
  have t := (h L i).add (g L i)
  unfold reading at *
  simpa only [map_add,Matrix.add_apply,Complex.add_re] using t

theorem Squares.scale (h : Squares U) {r : ℝ} (hr : 0 ≤ r) :
    Squares (fun x y => r • U x y) := by
  intro L i
  have t := (h L i).scale hr
  unfold reading at *
  simpa only [map_smul,Matrix.smul_apply,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero] using t

theorem squares_sum {J : Type} (s : Finset J) (Y : J → Z → Z → Mat I)
    (h : ∀ j, Squares (Y j)) : Squares (fun x y => ∑ j ∈ s, Y j x y) := by
  intro L i
  have t := tested_sum s (fun j => reading (Y j) L i) (fun j => h j L i)
  unfold reading at *
  simpa only [map_sum,Matrix.sum_apply,Complex.re_sum] using t

theorem squares_limit {Y : ℕ → Z → Z → Mat I} (h : ∀ n, Squares (Y n))
    (ht : ∀ x y, Tendsto (fun n => Y n x y) atTop (𝓝 (U x y))) : Squares U := by
  intro L i
  apply tested_limit (M := fun n => reading (Y n) L i) (fun n => h n L i)
  intro x y
  have hc : Continuous (fun X : Mat I => (both (L x) (L y) X i i).re) := by
    simp only [both_apply]
    fun_prop
  exact (hc.tendsto _).comp (ht x y)

#print axioms TwistedVacuum.Squares.both
#print axioms TwistedVacuum.Squares.add
#print axioms TwistedVacuum.Squares.scale
#print axioms TwistedVacuum.squares_sum
#print axioms TwistedVacuum.squares_limit

end TwistedVacuum
end

/-! One explicit quadratic correction gives an exact sum of paired channels. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
variable {I Z : Type} [Fintype I]
variable [DecidableEq I] {J : Type} [Fintype J]


def generator (A : Z → Mat I) (D : J → Z → Mat I) (x y : Z) : Map I :=
  both (A x) 1 + both 1 (A y) + ∑ j, both (D j x) (D j y)

def layer (A : Z → Mat I) (D : J → Z → Mat I) (n : ℕ) (x y : Z) : Map I :=
  corrected (generator A D x y) (both (A x) (A y)) n

theorem completed_pair (A B X : Mat I) (r : ℝ) :
    both (1 + r • A) (1 + r • B) X =
      X + r • ((both A 1 X + both 1 B X) + r • both A B X) := by
  simp only [both_apply, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul,star_trivial, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul,one_mul,mul_one,smul_add]
  abel

theorem layer_value (A : Z → Mat I) (D : J → Z → Mat I) (n : ℕ) (x y : Z) (X : Mat I) :
    let r := (n : ℝ)⁻¹
    layer A D n x y X = both (1 + r • A x) (1 + r • A y) X +
      r • ∑ j, both (D j x) (D j y) X := by
  dsimp only
  rw [completed_pair]
  simp only [layer,corrected,generator,add_apply,
    one_apply_eq_self,smul_apply,
    sum_apply,smul_add]
  abel

theorem preserves (A : Z → Mat I) (D : J → Z → Mat I) (n : ℕ)
    {U : Z → Z → Mat I} (h : Squares U) :
    Squares (fun x y => layer A D n x y (U x y)) := by
  have p := h.both (fun x => 1 + (n : ℝ)⁻¹ • A x)
  have q := squares_sum Finset.univ (fun j x y => both (D j x) (D j y) (U x y))
    (fun j => h.both (D j))
  simp_rw [layer_value]
  exact p.add (q.scale (by positivity))

theorem iterated (A : Z → Mat I) (D : J → Z → Mat I) (n m : ℕ)
    {U : Z → Z → Mat I} (h : Squares U) :
    Squares (fun x y => (layer A D n x y ^ m) (U x y)) := by
  induction m with
  | zero => simpa only [pow_zero,one_apply_eq_self] using h
  | succ m ih =>
    simp only [pow_succ',mul_apply_eq_comp]
    exact preserves A D n ih

#print axioms TwistedVacuum.generator
#print axioms TwistedVacuum.layer
#print axioms TwistedVacuum.completed_pair
#print axioms TwistedVacuum.layer_value
#print axioms TwistedVacuum.preserves
#print axioms TwistedVacuum.iterated

end TwistedVacuum
end

/-! Gram positivity of the full exponential on a pair of finite half-spaces. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
variable {I Z : Type} [Fintype I]
variable [DecidableEq I] {J : Type} [Fintype J]
variable [Nonempty I]


def evolve (A : Z → Mat I) (D : J → Z → Mat I) (U : Z → Z → Mat I) (x y : Z) :=
  exponential (generator A D x y) (U x y)

theorem evolves (A : Z → Mat I) (D : J → Z → Mat I)
    {U : Z → Z → Mat I} (h : Squares U) : Squares (evolve A D U) := by
  apply squares_limit
    (Y := fun n x y => (layer A D n x y ^ n) (U x y))
    (fun n => iterated A D n n h)
  intro x y
  let e : Map I →L[ℝ] Mat I := ContinuousLinearMap.apply ℝ (Mat I) (U x y)
  exact (e.continuous.tendsto _).comp
    (exponential_limit (generator A D x y) (both (A x) (A y)))

def amplitude (A : Z → Mat I) (D : J → Z → Mat I) (U L : Z → Mat I) (i : I) : Z → Z → ℝ :=
  reading (evolve A D (fun x y => U x * (U y)ᴴ)) L i

theorem positive_flow (A : Z → Mat I) (D : J → Z → Mat I) (U L : Z → Mat I) (i : I) :
    Tested (amplitude A D U L i) := evolves A D (square_kernel U) L i

#print axioms TwistedVacuum.evolve
#print axioms TwistedVacuum.evolves
#print axioms TwistedVacuum.amplitude
#print axioms TwistedVacuum.positive_flow

end TwistedVacuum
end

/-! Changing the scalar ring of the operator leaves the actual exponential action unchanged. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

omit [DecidableEq I] [Nonempty I] in
theorem compare_iterates (C : Mat I →L[ℂ] Mat I) (R : Map I) (h : ∀ X, C X = R X)
    (m : ℕ) (X : Mat I) : (C ^ m) X = (R ^ m) X := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ',pow_succ',mul_apply_eq_comp,
      mul_apply_eq_comp,ih,h]

theorem compare_exp (C : Mat I →L[ℂ] Mat I) (R : Map I) (h : ∀ X, C X = R X)
    (X : Mat I) : exponential C X = exponential R X := by
  let f : (Mat I →L[ℂ] Mat I) →L[ℂ] Mat I := ContinuousLinearMap.apply ℂ (Mat I) X
  let g : Map I →L[ℝ] Mat I := ContinuousLinearMap.apply ℝ (Mat I) X
  have hc := (f.continuous.tendsto _).comp (exponential_limit C 0)
  have hr := (g.continuous.tendsto _).comp (exponential_limit R 0)
  refine tendsto_nhds_unique (hc.congr' ?_) hr
  filter_upwards with n
  refine compare_iterates (corrected C 0 n) (corrected R 0 n) ?_ n X
  intro Y
  simp only [corrected,add_apply,one_apply_eq_self,
    smul_apply,zero_apply,h]

#print axioms TwistedVacuum.compare_iterates
#print axioms TwistedVacuum.compare_exp

end TwistedVacuum
end

/-! The entry signs stay fixed and the exit signs act on the common channel labels. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
variable {I Z : Type} [Fintype I]
variable [DecidableEq I] {J : Type} [Fintype J]


def twistFactor (s : ℝ) (b : Bool) : ℝ := if b then s else 1

def liftOp (A : Z → Mat I) (x : Bool × Z) : Mat I := A x.2

def lifted (D : J → Z → Mat I) (s : J → ℝ) (j : J) (x : Bool × Z) : Mat I :=
  twistFactor (s j) x.1 • D j x.2

def signed (A : Z → Mat I) (D : J → Z → Mat I) (s : J → ℝ) (x y : Z) : Map I :=
  both (A x) 1 + both 1 (A y) + ∑ j, s j • both (D j x) (D j y)

omit [DecidableEq I] in
theorem both_scale (a b : ℝ) (P Q : Mat I) :
    both (a • P) (b • Q) = (a * b) • both P Q := by
  ext1 X
  simp only [both_apply,Matrix.conjTranspose_smul,star_trivial,Matrix.smul_mul,
    Matrix.mul_smul,smul_apply,smul_smul,mul_comm b a]

omit [DecidableEq I] in
theorem lift_coefficient (c d : Bool) (P Q : Mat I) {t : ℝ} (h : t * t = 1) :
    both (twistFactor t c • P) (twistFactor t d • Q) =
      if c = d then both P Q else t • both P Q := by
  rw [both_scale]
  cases c <;> cases d <;> simp [twistFactor,h]

theorem lift_generator (A : Z → Mat I) (D : J → Z → Mat I) (s : J → ℝ)
    (h : ∀ j, s j * s j = 1) (x y : Bool × Z) :
    generator (liftOp A) (lifted D s) x y =
      if x.1 = y.1 then generator A D x.2 y.2 else signed A D s x.2 y.2 := by
  unfold generator signed liftOp lifted
  by_cases e : x.1 = y.1
  · simp only [lift_coefficient _ _ _ _ (h _),if_pos e]
  · simp only [lift_coefficient _ _ _ _ (h _),if_neg e]

#print axioms TwistedVacuum.twistFactor
#print axioms TwistedVacuum.liftOp
#print axioms TwistedVacuum.lifted
#print axioms TwistedVacuum.signed
#print axioms TwistedVacuum.both_scale
#print axioms TwistedVacuum.lift_coefficient
#print axioms TwistedVacuum.lift_generator

end TwistedVacuum
end
