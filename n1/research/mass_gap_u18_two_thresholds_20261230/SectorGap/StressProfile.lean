import SectorGap.Continuum
import XuGap.ActualStressNormalizationFromOriginal

/-!
# Arbitrary original stress profiles

In the older tagged client the time support is the fixed unit interval,
and the inner spatial ball has radius 2r. Keep the full quantifier over
the profiles and the exact margin 2ρ + 1 < 2r.
-/

noncomputable section
open MeasureTheory Set GoT XuGap XuGap.NativeSchwartz
open scoped ContDiff SchwartzMap ComplexConjugate
namespace SectorGap.Profile
open GoT.Ward GoT.WardLib GoT.WardLib.ModelCharges GoT.WardLib.StressCharge
open GoT.WardProof.ChargeExists

variable {T : Theory}

theorem support {r : ℝ} {η : ℝ → ℝ} {φ : Spatial → ℝ}
    (ht : ∀ t, 1 < |t| → η t = 0) (hx : ∀ y, 3*r ≤ ‖y‖ → φ y = 0)
    {f : HookFn} (h : ∀ x, f.val x = φ (spatialPart x)*η (timePart x)) :
    HasCompactSupport f.val := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Momentum) (1 + 3*r))
  intro x e
  rw [Metric.mem_closedBall,dist_zero_right]
  apply (split_norm x).trans
  change f.val x ≠ 0 at e
  rw [h] at e
  refine add_le_add ?_ ?_
  · rw [Real.norm_eq_abs]
    exact le_of_not_gt fun k => e (by rw [ht _ k,mul_zero])
  exact le_of_not_gt fun k => e (by rw [hx _ k.le,zero_mul])

theorem charge {r : ℝ} (hr : 0 < r) {η : ℝ → ℝ} {φ : Spatial → ℝ}
    (ht : ∀ t, 1 < |t| → η t = 0) (hv : (∫ t, η t) = 1)
    (hp : ∀ y, ‖y‖ ≤ 2*r → φ y = 1)
    {f : HookFn} (h : ∀ x, f.val x = φ (spatialPart x)*η (timePart x))
    (hc : HasCompactSupport f.val) :
    ChargeProfile 1 (2*r) (realSpaceTest f hc) := by
  refine ⟨realSpaceTest_compact _ _,η,fun y => φ ((WithLp.equiv 2 (Fin 3 → ℝ)).symm y),
    fun x => ?_,?_,hv,fun y hy => ?_⟩
  · change ((f.val x : ℝ) : ℂ) = _
    rw [h,mul_comm]
    rfl
  · apply closure_minimal _ isClosed_Icc
    intro t e
    exact abs_le.mp (le_of_not_gt fun k => e (ht t k))
  apply hp
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  simpa using hy

theorem name (h : SYM T) (M : Model T) (j : Fin 4) :
    upperStress (fzStress M.F (2 * M.c)) j 0 = lab T (T.momentumDensity j) 0 := by
  have c0 : (M.c : ℂ) ≠ 0 := by exact_mod_cast M.c_ne
  have k := StressMatch.stress_match (GoT.Proof.LabelAlgebra GoT.Proof.FieldTranslation) h
    (qq T) 1 (by rw [one_mul,mul_one]; exact qq_sq h) M.c (2 * M.c)
    (mul_ne_zero two_ne_zero M.c_ne) j
  rw [show (2 * M.c / ((2 * M.c : ℝ) : ℂ) : ℂ) = 1 by push_cast; field_simp,
    one_smul,StressMatch.real_density h] at k
  rw [upperStress,read_eq h,labL_eq,← map_smul,← k]
  rfl

theorem odd_zero (M : Model T) (j : Fin 4) (g : SpaceTest) (hg : HasCompactSupport ⇑g) :
    (M.Z.fields.smear (true,upperStress (fzStress M.F 2) j 0) g).act = 0 := by
  have e (i : RealTest) : M.F.smear i true (upperStress (fzStress M.F 2) j 0) = 0 := by
    simp only [upperStress,readTwo,map_smul,pauliRead_map,fz_even,pauliRead_zero,smul_zero]
  have t := M.C.sample g hg true (upperStress (fzStress M.F 2) j 0)
  rw [M.label,e,e,smul_zero,add_zero] at t
  exact t.symm

/-- The even singleton, with its index raised, already reads the
physical momentum density on every compact hook. -/
theorem density (h : SYM T) (M : Model T) (unit : M.c = 1)
    (j : Fin 4) (f : HookFn) (hf : HasCompactSupport f.val) (x : M.J.resolution.smooth) :
    (M.Z.fields.hookOperator (false,upperStress (fzStress M.F 2) j 0) f x : T.H) =
      T.field (T.momentumDensity j) (realSpaceTest f hf) (low M x) := by
  have a := name h M j
  rw [unit,mul_one] at a
  have b := GoT.WardLib.StressCharge.density M (T.momentumDensity j) f hf x
  rw [← a,chart_core M.C _ f hf] at b
  rw [M.Z.fields.hook_compact _ f hf]
  change (((M.Z.fields.smear (M.C.label false _) _).act x +
    (M.Z.fields.smear (M.C.label true _) _).act x : M.J.resolution.smooth) : T.H) = _ at b
  rw [M.label,M.label,odd_zero M j _ (realSpaceTest_compact f hf),
    LinearMap.zero_apply,add_zero] at b
  exact b

end SectorGap.Profile

#print axioms SectorGap.Profile.support
#print axioms SectorGap.Profile.charge
#print axioms SectorGap.Profile.name
#print axioms SectorGap.Profile.odd_zero
#print axioms SectorGap.Profile.density
