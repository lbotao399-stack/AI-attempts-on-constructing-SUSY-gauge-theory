import XuGap.PositiveColumn
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Simultaneous approximation on a family of one-sided time orbits

The operators for different scales act on copies of the same Banach
space. The approximation takes place in their supremum norm. There
is no continuity requirement in the scale variable.
-/
noncomputable section
open Filter Topology Set MeasureTheory
open scoped ENNReal
namespace XuGap

abbrev SupFamily (ι E : Type*) [NormedAddCommGroup E] :=
  lp (fun _ : ι => E) ∞

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def familyValue (i : ι) : SupFamily ι E →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun := fun x : SupFamily ι E => x i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1
    (fun x => by simpa only [one_mul] using lp.norm_apply_le_norm ENNReal.top_ne_zero x i)

theorem familyValue_bound (i : ι) (x : SupFamily ι E) : ‖familyValue i x‖ ≤ ‖x‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero x i

def liftFamily (B : ι → E →L[ℂ] E) (h : ∀ i, ‖B i‖ ≤ 1) :
    SupFamily ι E →L[ℂ] SupFamily ι E :=
  let b (x : SupFamily ι E) (i : ι) : ‖B i (x i)‖ ≤ ‖x‖ :=
    ((B i).le_of_opNorm_le (h i) _).trans ((one_mul _).trans_le (familyValue_bound i x))
  LinearMap.mkContinuous
    { toFun := fun x : SupFamily ι E =>
        ⟨fun i => B i (x i), memℓp_infty ⟨‖x‖, by rintro _ ⟨i,rfl⟩; exact b x i⟩⟩
      map_add' := fun x y => lp.ext (funext fun i => map_add (B i) (x i) (y i))
      map_smul' := fun z x => lp.ext (funext fun i => map_smul (B i) z (x i)) } 1
    (fun x => by rw [one_mul]; exact lp.norm_le_of_forall_le (norm_nonneg _) (b x))

theorem liftFamily_bound (B : ι → E →L[ℂ] E) (h : ∀ i, ‖B i‖ ≤ 1) :
    ‖liftFamily B h‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  apply lp.norm_le_of_forall_le (norm_nonneg _)
  intro i
  simpa only [one_mul] using ((B i).le_of_opNorm_le (h i) (x i)).trans
    (mul_le_mul_of_nonneg_left (familyValue_bound i x) zero_le_one)

structure UniformOrbit (ι E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  B : ι → ℕ → E →L[ℂ] E
  bound : ∀ i j, ‖B i j‖ ≤ 1
  block : ι → ℕ → ℝ → E
  motion : ∀ i j t, HasDerivAt (block i j) (blockGenerator j (B i j) (block i j t)) t
  cost : ℕ → ℝ
  nonneg : ∀ j, 0 ≤ cost j
  point : ∀ i j t, ‖block i j t‖ ≤ cost j
  rapid : Summable (fun j : ℕ => (1+(j:ℝ))*cost j)

variable (T : UniformOrbit ι E)

def UniformOrbit.origin (j : ℕ) : SupFamily ι E :=
  ⟨fun i => T.block i j 0, memℓp_infty ⟨T.cost j, by
    rintro _ ⟨i,rfl⟩
    exact T.point i j 0⟩⟩

def UniformOrbit.column : PositiveColumn (SupFamily ι E) where
  v := T.origin
  B j := liftFamily (fun i => T.B i j) (fun i => T.bound i j)
  bound j := liftFamily_bound _ _
  rapid := Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun j => mul_le_mul_of_nonneg_left
      (lp.norm_le_of_forall_le (T.nonneg j) (fun i => T.point i j 0))
      (by positivity)) T.rapid

theorem UniformOrbit.sum_cost : Summable T.cost :=
  Summable.of_nonneg_of_le T.nonneg
    (fun j => le_mul_of_one_le_left (T.nonneg j) (le_add_of_nonneg_right (Nat.cast_nonneg j)))
    T.rapid

def UniformOrbit.full (i : ι) (t : ℝ) := ∑' j, T.block i j t

variable [CompleteSpace E]

theorem UniformOrbit.term_value (i : ι) (j : ℕ) (t : ℝ) :
    familyValue i (T.column.term j t) = T.block i j t := by
  let a (s : ℝ) := familyValue i (T.column.term j s)
  have hd (s : ℝ) : HasDerivAt a (blockGenerator j (T.B i j) (a s)) s := by
    have h := (raisedBlock_diff j (T.column.B j) (T.column.v j) ↑s).scomp s
      (Complex.ofRealCLM.hasDerivAt (x := s))
    simp only [Complex.ofRealCLM_apply,Complex.ofReal_one,one_smul] at h
    exact ((familyValue (E := E) i).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt _ h
  have hz : a 0 = T.block i j 0 := by
    unfold a PositiveColumn.term
    rw [Complex.ofReal_zero,raisedBlock_origin]
    rfl
  have h := raisedBlock_real j (T.B i j) _ hd t
  rw [hz] at h
  exact h.symm.trans (raisedBlock_real j (T.B i j) _ (T.motion i j) t)

theorem UniformOrbit.eval (i : ι) (t : ℝ) :
    familyValue i (T.column.wave t) = T.full i t := by
  have h := (familyValue (E := E) i).hasSum
    (T.column.summable (z := (t:ℂ)) (by simp [upperEdge])).hasSum
  simp only [Function.comp_def,T.term_value] at h
  exact h.tsum_eq.symm

theorem UniformOrbit.continuous_wave :
    Continuous (fun t : ℝ => T.column.wave t) :=
  T.column.regular.continuousOn.comp_continuous Complex.continuous_ofReal
    (fun _ => by simp [upperEdge])

omit [CompleteSpace E] in
theorem UniformOrbit.full_bound (i : ι) (t : ℝ) : ‖T.full i t‖ ≤ ∑' j, T.cost j :=
  tsum_of_norm_bounded T.sum_cost.hasSum (fun j => T.point i j t)

theorem UniformOrbit.wave_bound (t : ℝ) : ‖T.column.wave t‖ ≤ ∑' j, T.cost j := by
  apply lp.norm_le_of_forall_le (tsum_nonneg T.nonneg)
  intro i
  change ‖familyValue i (T.column.wave t)‖ ≤ _
  rw [T.eval]
  exact T.full_bound i t

theorem UniformOrbit.simultaneous {r δ : ℝ} (hr : 0 < r) (hd : 0 < δ)
    {a : ℝ → ℂ} (ha : Integrable a) :
    ∃ c : ShortShift r →₀ ℂ, ∀ i,
      ‖(∫ t, a t • T.full i t) - shortSum c (T.full i)‖ < δ := by
  have hi : Integrable (fun t : ℝ => a t • T.column.wave t) := by
    refine (ha.norm.mul_const (∑' j, T.cost j)).mono'
      (ha.aestronglyMeasurable.smul T.continuous_wave.aestronglyMeasurable) ?_
    filter_upwards with t
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (T.wave_bound t) (norm_nonneg _)
  obtain ⟨c,hc⟩ := T.column.approximate hr hd a hi
  refine ⟨c,fun i => ?_⟩
  have hk := (familyValue_bound i _).trans_lt hc
  rw [map_sub,← (familyValue i).integral_comp_comm hi,shortSum,map_sum] at hk
  simpa only [map_smul,T.eval,shortSum] using hk

#print axioms XuGap.familyValue_bound
#print axioms XuGap.liftFamily_bound
#print axioms XuGap.UniformOrbit.sum_cost
#print axioms XuGap.UniformOrbit.term_value
#print axioms XuGap.UniformOrbit.eval
#print axioms XuGap.UniformOrbit.continuous_wave
#print axioms XuGap.UniformOrbit.full_bound
#print axioms XuGap.UniformOrbit.wave_bound
#print axioms XuGap.UniformOrbit.simultaneous

end XuGap
