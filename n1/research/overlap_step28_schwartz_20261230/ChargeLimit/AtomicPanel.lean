import ChargeLimit.Norming
import ChargeLimit.ChamberMaps

/-! Normalize evaluation at a site by the panel's jet cost, including
the zeroth seminorm. A finite set of probes controls any linear
combination of the given site evaluations. -/
noncomputable section
open Paper Set
namespace ChargeLimit.Ordered.Panel
variable {k : ℕ} (n : ℕ) (J : Jets)

def mass (i : ℕ) := jetSum (insert (0,0) J) (sampleAt k n i).val

lemma mass_nonneg (i : ℕ) : 0 ≤ mass (k:=k) n J i := jetSum_nonneg _ _

lemma value_bound {K : Jets} (hj : (0,0) ∈ K) (x : Points k) (f : SchwartzMap (Points k) ℂ) :
    ‖f x‖ ≤ jetSum K f := by
  let F (j : ℕ × ℕ) : ℝ := SchwartzMap.seminorm ℂ j.1 j.2 f
  have hn (i : ℕ × ℕ) (_ : i ∈ K) : 0 ≤ F i := apply_nonneg _ _
  have he : F (0,0) ≤ ∑ i ∈ K, F i := Finset.single_le_sum hn hj
  have hx : ‖f x‖ ≤ F (0,0) := f.norm_le_seminorm ℂ x
  exact hx.trans he

lemma eval_le (x : Points k) (i : ℕ) :
    ‖(sampleAt k n i).val x‖ ≤ mass (k:=k) n J i :=
  value_bound (Finset.mem_insert_self (0,0) J) x (sampleAt k n i).val

def scaled (x : Points k) (i : ℕ) :=
  (sampleAt k n i).val x / (mass (k:=k) n J i:ℂ)

lemma scaled_norm (x : Points k) (i : ℕ) : ‖scaled n J x i‖ ≤ 1 := by
  rw [scaled,norm_div,Complex.norm_real,Real.norm_of_nonneg (mass_nonneg _ _ _)]
  exact div_le_one_of_le₀ (eval_le n J x i) (mass_nonneg _ _ _)

lemma scaled_mul (x : Points k) (i : ℕ) :
    scaled n J x i * (mass (k:=k) n J i:ℂ) = (sampleAt k n i).val x := by
  by_cases he : mass (k:=k) n J i = 0
  · have hz := norm_le_zero_iff.mp ((eval_le n J x i).trans_eq he)
    rw [he,Complex.ofReal_zero,mul_zero,hz]
  exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr he)

def atom (x : Points k) : Readings :=
  BoundedContinuousFunction.mkOfBound ⟨scaled n J x,continuous_of_discreteTopology⟩ 2
    (fun i j => (dist_le_norm_add_norm (scaled n J x i) (scaled n J x j)).trans
      ((add_le_add (scaled_norm n J x i) (scaled_norm n J x j)).trans_eq (by norm_num)))

variable {ι : Type} [Fintype ι] (x : ι → Points k)

def space := Submodule.span ℂ (Set.range (atom n J ∘ x))

instance : FiniteDimensional ℂ (space n J x) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

def probes := (norming (space n J x)).choose

def evaluate (w : ι → ℂ) (i : ℕ) := ∑ a, w a * (sampleAt k n i).val (x a)

def linear (w : ι → ℂ) : Readings := ∑ a, w a • atom n J (x a)

lemma linear_apply (w : ι → ℂ) (i : ℕ) :
    linear n J x w i * (mass (k:=k) n J i:ℂ) = evaluate n x w i := by
  simp only [linear,BoundedContinuousFunction.sum_apply,BoundedContinuousFunction.smul_apply,
    smul_eq_mul,Finset.sum_mul,mul_assoc,evaluate]
  exact Finset.sum_congr rfl fun a _ => congrArg (w a * ·) (scaled_mul n J (x a) i)

theorem controls (w : ι → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hs : ∀ i ∈ probes n J x, ‖evaluate n x w i‖ ≤ C * mass (k:=k) n J i) (i : ℕ) :
    ‖evaluate n x w i‖ ≤ (2*C) * mass (k:=k) n J i := by
  have he (j : ℕ) : ‖evaluate n x w j‖ = ‖linear n J x w j‖ * mass (k:=k) n J j := by
    rw [← linear_apply n J,norm_mul,Complex.norm_real,Real.norm_of_nonneg (mass_nonneg _ _ _)]
  have hu : linear n J x w ∈ space n J x :=
    Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a,rfl⟩)
  have hb : ‖linear n J x w‖ ≤ 2*C := by
    apply (norming (space n J x)).choose_spec _ hu C hC
    intro j hj
    rcases (mass_nonneg (k:=k) n J j).eq_or_lt with hz|hp
    · have ha (a : ι) : atom n J (x a) j = 0 := by
        change scaled _ _ _ _ = _
        simp [scaled,← hz]
      simpa only [linear,BoundedContinuousFunction.sum_apply,BoundedContinuousFunction.smul_apply,
        ha,smul_zero,Finset.sum_const_zero,norm_zero] using hC
    exact le_of_mul_le_mul_right ((he j).symm.trans_le (hs j hj)) hp
  rw [he]
  exact mul_le_mul_of_nonneg_right (((linear n J x w).norm_coe_le_norm i).trans hb)
    (mass_nonneg _ _ _)

end ChargeLimit.Ordered.Panel
