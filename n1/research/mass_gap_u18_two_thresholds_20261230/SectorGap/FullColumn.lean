import SectorGap.ColumnCost
import XuGap.ActualCommonRNFieldRegister

/-!
# Band registration and exact recovery of both adjoints

The column estimates do not by themselves identify their sum. Test the
partial sums against every smooth vector using the original adjoint.
-/

noncomputable section
open XuGap Filter Topology
open scoped InnerProductSpace
namespace SectorGap.Register

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S : JointSpectrum H} {L ι : Type} [Group L] [TopologicalSpace L]
  (Z : ContinuumSector S L ι) (F : CoreField S.resolution.smooth)

include Z in
theorem input_bound :
    ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ j : ℕ, ‖col S F j‖ ≤ C * (1+(j:ℝ))^m := by
  obtain ⟨m,C,hC,h⟩ := output_cost Z 0 F
  refine ⟨m,C,hC,fun j => (col S F j).opNorm_le_bound (by positivity) (fun v => ?_)⟩
  rw [col_value,Submodule.norm_coe]
  simpa only [ep_zero] using h j v

def factor (r : ℕ) : ℝ := max 1 (2^r * (2 * 2^r))

theorem band_bound (r k : ℕ) (x : S.resolution.smooth) :
    (1+(k:ℝ))^r * ‖S.resolution.band k x‖ ≤ factor r * ep Z.fields.susy.shiftEnergy r x := by
  rcases k.eq_zero_or_pos with hk|hk
  · subst k
    simp only [Nat.cast_zero,add_zero,one_pow,one_mul]
    have h := (S.resolution.band 0).le_of_opNorm_le (S.resolution.contract 0) x
    rw [one_mul,Submodule.norm_coe] at h
    exact (h.trans (ep_includes Z.fields.susy.up r x)).trans
      (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
  · exact (S.resolution.band_cost Z.fields.susy Z.energy S.intervals r x hk).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

include Z in
theorem output_bound (r : ℕ) :
    ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ j k : ℕ,
      (1+(k:ℝ))^r * ‖S.resolution.band k * col S F j‖ ≤ C * (1+(j:ℝ))^m := by
  obtain ⟨m,C,hC,h⟩ := output_cost Z r F
  have hf : 0 ≤ factor r := zero_le_one.trans (le_max_left _ _)
  refine ⟨m,factor r*C,mul_nonneg hf hC,fun j k => ?_⟩
  have hw : 0 < (1+(k:ℝ))^r := by positivity
  refine (le_div_iff₀' hw).mp ((S.resolution.band k * col S F j).opNorm_le_bound
    (by positivity) (fun v => ?_))
  rw [div_mul_eq_mul_div,le_div_iff₀' hw,ContinuousLinearMap.mul_apply,col_value,
    mul_assoc (factor r),mul_assoc (factor r)]
  exact (band_bound Z r k _).trans (mul_le_mul_of_nonneg_left (h j v) hf)

def full : ActualRNFullFieldRegister S.resolution :=
  let b := input_bound Z F
  let a := output_bound Z F
  { cols := col S F
    m := b.choose
    K := b.choose_spec.choose
    Knonneg := b.choose_spec.choose_spec.1
    Kbound := b.choose_spec.choose_spec.2
    M := fun r => (a r).choose
    L := fun r => (a r).choose_spec.choose
    Lnonneg := fun r => (a r).choose_spec.choose_spec.1
    Lbound := fun r => (a r).choose_spec.choose_spec.2 }

theorem total_value (x : S.resolution.smooth)
    (hs : Summable (fun j => col S F j (S.resolution.band j x))) :
    actualRNFieldTotal S.resolution (col S F) x = (F.act x : H) := by
  apply sub_eq_zero.mp
  apply S.resolution.dense.eq_zero_of_inner_left (𝕜 := ℂ)
  intro y
  rw [inner_sub_left,sub_eq_zero,F.formal]
  have ht := hs.hasSum.tendsto_sum_nat
  refine tendsto_nhds_unique (ht.inner (tendsto_const_nhds (x := (y:H))))
    (((S.resolution.exhaustive x).inner (tendsto_const_nhds (x := (F.back y:H)))).congr'
      (Eventually.of_forall (fun n => ?_)))
  simp only [sum_inner,col_right]
  simp only [col_value,F.formal,piece]

theorem full_act : (full Z F).act = F.act := by
  apply LinearMap.ext
  intro x
  let D := full Z F
  exact Subtype.ext (total_value F x
    (actualRNFieldColumn_summable S.resolution D.cols D.m D.K D.Knonneg D.Kbound x))

theorem paired (j k : ℕ) (x y : H) :
    ⟪(full Z F).cols j (S.resolution.band j x),S.resolution.band k y⟫_ℂ =
    ⟪S.resolution.band j x,(full Z F.reverse).cols k (S.resolution.band k y)⟫_ℂ := by
  change ⟪col S F j _,_⟫_ℂ = ⟪_,col S F.reverse k _⟫_ℂ
  rw [col_right,col_right,col_value,col_value]
  exact F.formal (piece S j x) (piece S k y)

omit [CompleteSpace H] in
theorem eq_core {R : UnitResolution H} {A B : CoreField R.smooth}
    (h : A.act = B.act) (k : A.back = B.back) : A = B := by
  cases A with
  | mk a b p =>
    cases B with
    | mk a' b' q =>
      change a = a' at h
      change b = b' at k
      subst a' b'
      rfl

theorem full_core : (full Z F).core (full Z F.reverse) (paired Z F) = F :=
  eq_core (full_act Z F) (full_act Z F.reverse)

#print axioms SectorGap.Register.input_bound
#print axioms SectorGap.Register.output_bound
#print axioms SectorGap.Register.full_act
#print axioms SectorGap.Register.full_core

end SectorGap.Register
