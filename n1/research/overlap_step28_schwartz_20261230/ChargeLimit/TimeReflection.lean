import ChargeLimit.EuclideanPhase
import ChargeLimit.ScaleTest

/-! Reflection of a scalar Euclidean insertion, including the
conjugation of the test. No time reflection axiom is imposed. -/
noncomputable section
open Paper Complex MeasureTheory
open scoped ComplexConjugate
namespace ChargeLimit.Tubes
open Physical

def reverseTime (x : X) : X := WithLp.toLp 2 fun μ => if μ = 3 then -x μ else x μ

lemma reverseTime_twice (x : X) : reverseTime (reverseTime x) = x := by
  ext μ
  by_cases hm : μ = 3 <;> simp [reverseTime,hm]

def theta : X ≃ₗᵢ[ℝ] X where
  toFun := reverseTime
  invFun := reverseTime
  left_inv := reverseTime_twice
  right_inv := reverseTime_twice
  map_add' x y := by
    ext μ
    by_cases hm : μ = 3 <;> simp [reverseTime,hm,add_comm]
  map_smul' t x := by
    ext μ
    by_cases hm : μ = 3 <;> simp [reverseTime,hm]
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun μ _ => ?_
    by_cases hm : μ = 3 <;> simp [reverseTime,hm]

@[simp] lemma theta_twice (x : X) : theta (theta x) = x := reverseTime_twice x

@[simp] lemma theta_time (x : X) : theta x 3 = - x 3 := by
  change reverseTime x 3 = _
  simp [reverseTime]

@[simp] lemma theta_space (x : X) (i : Fin 3) : theta x i.castSucc = x i.castSucc := by
  change reverseTime x i.castSucc = _
  simp [reverseTime,show i.castSucc ≠ 3 from Fin.castSucc_ne_last i]

def reflect (f : Test) : Test :=
  mirror (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ theta.toContinuousLinearEquiv f)

lemma reflect_apply (f : Test) (x : X) : reflect f x = conj (f (theta x)) := rfl

lemma reflect_twice (f : Test) : reflect (reflect f) = f := by
  ext x
  simp [reflect_apply]

lemma reflect_support {x : X} {f : Test} (h : x ∈ tsupport (reflect f)) : theta x ∈ tsupport f := by
  rw [reflect,mirror_support] at h
  exact tsupport_comp_subset_preimage f theta.continuous h

lemma reflect_compact {f : Test} (hf : HasCompactSupport (⇑f)) :
    HasCompactSupport (⇑(reflect f)) := by
  change IsCompact (tsupport (reflect f))
  rw [reflect,mirror_support]
  exact hf.comp_homeomorph theta.toHomeomorph

lemma reflect_dilate {s : ℝ} (hs : 0 < s) (f : Test) :
    reflect (dilate s f) = dilate s (reflect f) := by
  ext x
  rw [reflect_apply,dilate_apply hs,dilate_apply hs,reflect_apply,map_smul theta]

lemma phase_reflect (x p : X) : singlePhase (theta x) p = conj (singlePhase x (-p)) := by
  simp [phase_split,Finset.sum_neg_distrib,map_ofNat]

end ChargeLimit.Tubes
