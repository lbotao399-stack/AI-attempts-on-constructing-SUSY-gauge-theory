import TranslatedModes

/-! Exact independently centred joint test, compact Fourier pullback and
uniform jet loss for the fixed scale. No physical translation-invariance
assumption is used: these are test-side coordinate maps. -/
set_option autoImplicit false
noncomputable section
open scoped Topology SchwartzMap BigOperators ContDiff
open Filter Set Step18.Canonical Step16Joint Step17Prep.Product
open Step17Prep.JointDensity Step17Prep.JointDensity.Port Step17Prep.JointRealization
namespace Step17Prep.JointUniform

/-- Translate the full configuration, allowing every point's shift to differ,
then flatten with the exact fixed scale. A test originally centered at v is
now centered at zero. -/
def centerFlat {k : ℕ} (v : Configuration k) : JointTest k →L[ℂ] FlatTest (4*k) :=
  (flattenTest k fixedScale fixedScale_ne).comp (SchwartzMap.compSubConstCLM ℂ (-v))

def uncenterFlat {k : ℕ} (v : Configuration k) : FlatTest (4*k) →L[ℂ] JointTest k :=
  (SchwartzMap.compSubConstCLM ℂ v).comp (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaledFlat k fixedScale fixedScale_ne))

@[simp] theorem centerFlat_apply {k : ℕ} (v : Configuration k) (f : JointTest k) (y : Fin (4*k)→ℝ) :
    centerFlat v f y=f ((scaledFlat k fixedScale fixedScale_ne).symm y + v) := by
  change f ((scaledFlat k fixedScale fixedScale_ne).symm y - -v)=_
  rw [sub_neg_eq_add]

@[simp] theorem uncenterFlat_apply {k : ℕ} (v : Configuration k) (g : FlatTest (4*k)) (x : Configuration k) :
    uncenterFlat v g x=g (scaledFlat k fixedScale fixedScale_ne (x-v)) := rfl

@[simp] theorem uncenter_center {k : ℕ} (v : Configuration k) (f : JointTest k) :
    uncenterFlat v (centerFlat v f)=f := by
  ext x
  rw [uncenterFlat_apply,centerFlat_apply,ContinuousLinearEquiv.symm_apply_apply,sub_add_cancel]

/-- Every localized test supported in physical radius 2 around its independent
position centres is carried into the actual flat middle half-cell. -/
theorem centerFlat_in_box {k : ℕ} (v : Configuration k) (f : JointTest k)
    (hf : ∀x∈tsupport f,‖x-v‖≤2) : centerFlat v f ∈ BoxTest (4*k) := by
  intro y hy q
  let e := scaledFlat k fixedScale fixedScale_ne
  have he : (⇑(centerFlat v f) : (Fin (4*k)→ℝ)→ℂ)=fun y=>f (e.symm y+v) := funext (centerFlat_apply v f)
  rw [he] at hy
  have hx : e.symm y+v∈tsupport f := tsupport_comp_subset_preimage f
    (f:=fun y=>e.symm y+v) (e.symm.continuous.add continuous_const) hy
  have hnorm : ‖e.symm y‖≤2 := by simpa using hf _ hx
  have hcoord : |(e.symm y) (finProdFinEquiv.symm q).2 (finProdFinEquiv.symm q).1|≤2 := by
    rw [←Real.norm_eq_abs]
    exact ((PiLp.norm_apply_le _ _).trans (norm_le_pi_norm _ _)).trans hnorm
  have hyq : y q=fixedScale*(e.symm y) (finProdFinEquiv.symm q).2 (finProdFinEquiv.symm q).1 := by
    calc
      _ = e (e.symm y) q := congrArg (fun z=>z q) (e.apply_symm_apply y).symm
      _ = _ := rfl
  rw [hyq,abs_mul,abs_of_nonneg (by norm_num : 0≤fixedScale)]
  linarith

/-- The single compact support of all transported Fourier modes and partial
sums about these centres, expressed as the actual affine-image cube. -/
def shiftedCube {k : ℕ} (v : Configuration k) : Set (Configuration k) :=
  (fun y : Fin (4*k)→ℝ => (scaledFlat k fixedScale fixedScale_ne).symm y+v) '' closedCube (4*k) (origin (4*k))

theorem shiftedCube_compact {k : ℕ} (v : Configuration k) : IsCompact (shiftedCube v) :=
  (compact_closedCube (origin (4*k))).image ((scaledFlat k fixedScale fixedScale_ne).symm.continuous.add continuous_const)

/-- True support inclusion for any flat test supported in the closed outer
cube after the exact independent uncentering. -/
theorem uncenter_support {k : ℕ} (v : Configuration k) (g : FlatTest (4*k))
    (hg : tsupport g⊆closedCube (4*k) (origin (4*k))) : tsupport (uncenterFlat v g)⊆shiftedCube v := by
  intro x hx
  let e := scaledFlat k fixedScale fixedScale_ne
  have h : (⇑(uncenterFlat v g) : Configuration k→ℂ)=fun y=>g (e (y-v)) := funext (uncenterFlat_apply v g)
  rw [h] at hx
  have hy := tsupport_comp_subset_preimage g (f:=fun y=>e (y-v)) (e.continuous.comp (continuous_id.sub continuous_const)) hx
  refine ⟨e (x-v),hg hy,?_⟩
  change e.symm (e (x-v))+v=x
  rw [e.symm_apply_apply,sub_add_cancel]

theorem uncenter_compact {k : ℕ} (v : Configuration k) (g : FlatTest (4*k))
    (hg : tsupport g⊆closedCube (4*k) (origin (4*k))) : HasCompactSupport (uncenterFlat v g) :=
  HasCompactSupport.of_support_subset_isCompact (shiftedCube_compact v) ((subset_tsupport _).trans (uncenter_support v g hg))

/-- A flat one-point test pulled back to its independent physical centre. -/
def movedOne (v : Paper.Space) (g : FlatTest 4) : OneTest :=
  SchwartzMap.compSubConstCLM ℂ v (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaledPoint fixedScale fixedScale_ne) g)

@[simp] theorem movedOne_apply (v : Paper.Space) (g : FlatTest 4) (x : Paper.Space) :
    movedOne v g x=g (scaledPoint fixedScale fixedScale_ne (x-v)) := rfl

@[simp] theorem lift_movedOne (v : Paper.Space) (g : FlatTest 4) : liftOne (movedOne v g)=movedFlat v g := by ext x; rfl

theorem movedOne_compact (v : Paper.Space) (g : FlatTest 4) (hg : HasCompactSupport g) :
    HasCompactSupport (movedOne v g) := by
  exact (hg.comp_homeomorph (scaledPoint fixedScale fixedScale_ne).toHomeomorph).comp_homeomorph (Homeomorph.addRight (-v))

/-- Literal joint uncentred Fourier mode = product of separately translated
one-point Fourier modes. This uses only prior test-space factorization. -/
theorem uncenterMode_product {k : ℕ} (v : Configuration k) (n : Fin (4*k)→ℤ) (x : Configuration k) :
    uncenterFlat v (modeTest (origin (4*k)) margin (by norm_num [margin]) n) x =
      ∏j,movedOne (v j) (blockMode n j) (x j) := by
  change cutoffMode (4*k) (origin (4*k)) margin n (scaledFlat k fixedScale fixedScale_ne (x-v)) = _
  rw [cutoffMode_position_factor]
  apply Finset.prod_congr rfl
  intro j hj
  rw [scaledFlat_block]
  rfl

/-- Joint unweighted derivative seminorm is unchanged by independent
translation of the test arguments (ordinary vector translation in joint space). -/
theorem jointJet_translate_le {k : ℕ} (r : ℕ) (v : Configuration k) (f : JointTest k) :
    jointJet k r (SchwartzMap.compSubConstCLM ℂ v f)≤jointJet k r f := by
  apply Seminorm.finset_sup_apply_le (apply_nonneg _ _)
  intro j hj
  apply SchwartzMap.seminorm_le_bound ℂ 0 j _ (apply_nonneg _ _)
  intro x
  rw [pow_zero,one_mul]
  change ‖iteratedFDeriv ℝ j (fun y : Configuration k=>f (y-v)) x‖≤_
  rw [iteratedFDeriv_comp_sub]
  exact jointJet_deriv (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) f _

/-- The uniform cost of centering and flattening through a given derivative
order is exactly the fixed-scale inverse linear norm, independent of centres. -/
theorem centerFlat_jet {k : ℕ} (r : ℕ) (v : Configuration k) (f : JointTest k) :
    jetMax (4*k) r (centerFlat v f) ≤ (max 1 ‖(scaledFlat k fixedScale fixedScale_ne).symm.toContinuousLinearMap‖)^r*jointJet k r f := by
  unfold centerFlat
  apply (flattenTest_jet fixedScale fixedScale_ne r _).trans
  exact mul_le_mul_of_nonneg_left (jointJet_translate_le r (-v) f) (by positivity)

/-- Actual Step16 localized partition test has radius-two support around the
independent position centres. -/
theorem localize_radius {k : ℕ} (n : Fin (4*k)→ℤ) (f : JointTest k) :
    ∀x∈tsupport ((localize k n f : compactTests k) : JointTest k), ‖x-translationCenter k n‖≤2 := by
  intro x hx
  have he : (⇑((localize k n f : compactTests k) : JointTest k) : Configuration k→ℂ) =
      fun y=>partitionBump k n y*f y := funext (localize_apply k n f)
  rw [he] at hx
  exact partitionBump_tsupport_subset_ball k n (tsupport_mul_subset_left hx)

#print axioms centerFlat_in_box
#print axioms uncenter_support
#print axioms uncenterMode_product
#print axioms centerFlat_jet
#print axioms localize_radius
end Step17Prep.JointUniform
