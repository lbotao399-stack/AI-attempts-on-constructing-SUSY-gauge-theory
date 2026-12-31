import Mathlib.MeasureTheory.Group.Measure
import AuxBoundary.FineHaarSplit
import AuxBoundary.FineReflectionWeight
import Mathlib.MeasureTheory.Group.MeasurableEquiv

/-! Copy of `n1/research/overlap_actual_source_20261231/auxiliary-boundary/ReflectedFineHaar.lean` by Renko6626 (commit `fd26954ee`);
only the module names and the namespace (`Step18Aux.Boundary` there) are changed. -/

/-! Reflect the actual negative fine links into positive fine coordinates,
preserving the normalized product Haar exactly. Normal links are inverted,
tangential links are simply reindexed. The two shared tangent slices stay
pointwise fixed. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace AuxBoundary
open Paper MeasureTheory
open scoped Topology

theorem mLink_tag {N : ℕ+} {axis : Fin 4} (e : MLinks N axis) :
    linkTag axis e.val.val=.minus := by
  have hb := e.val.property
  have hp := e.property
  cases he:linkTag axis e.val.val
  · exact (hb he).elim
  · exact (hp he).elim
  · rfl

theorem reflect_mLink_tag {N : ℕ+} {axis : Fin 4} (e : MLinks N axis) :
    linkTag axis (reflectLink axis e.val.val)=.plus := by
  rw [reflectLink_tag,mLink_tag]
  rfl

theorem reflect_pLink_tag {N : ℕ+} {axis : Fin 4} (e : PLinks N axis) :
    linkTag axis (reflectLink axis e.val.val)=.minus := by
  rw [reflectLink_tag,e.property]
  rfl

/-- The literal reflected roots provide a bijection of strict half link
sets, with no duplicated normal crossing links. -/
def minusPlusEquiv (N : ℕ+) (axis : Fin 4) : MLinks N axis≃PLinks N axis where
  toFun e := ⟨⟨reflectLink axis e.val.val,by rw [reflect_mLink_tag e]; decide⟩,reflect_mLink_tag e⟩
  invFun e := ⟨⟨reflectLink axis e.val.val,by rw [reflect_pLink_tag e]; decide⟩,
    by rw [reflect_pLink_tag e]; decide⟩
  left_inv e := Subtype.ext (Subtype.ext (reflectLink_twice (N:=N) axis e.val.val))
  right_inv e := Subtype.ext (Subtype.ext (reflectLink_twice (N:=N) axis e.val.val))

def invertNormal (N : ℕ+) (axis : Fin 4) (e : MLinks N axis) : SU2≃ᵐSU2 :=
  if e.val.val.2=axis then MeasurableEquiv.inv SU2 else MeasurableEquiv.refl SU2

/-- On this compact, noncommutative SU(2), every probability left-Haar
measure equals the owner's normalized Haar, by the compact-group uniqueness
theorem (not the commutative-group inversion instance). -/
theorem normalized_left_unique (μ : Measure SU2) [IsProbabilityMeasure μ]
    [Measure.IsMulLeftInvariant μ] : μ=haar := by
  have h := Measure.isMulInvariant_eq_smul_of_compactSpace μ haar
  have h₁ := congrArg (fun m : Measure SU2=>m Set.univ) h
  have hh : Measure.haarScalarFactor μ haar=1 := by
    simpa using h₁.symm
  rw [h,hh,one_smul]

theorem actual_haar_right : Measure.IsMulRightInvariant haar := by
  constructor
  intro g
  letI : IsProbabilityMeasure (Measure.map (·*g) haar) :=
    Measure.isProbabilityMeasure_map (measurable_mul_const g).aemeasurable
  exact normalized_left_unique _

theorem actual_haar_inv : Measure.IsInvInvariant haar := by
  letI : Measure.IsMulRightInvariant haar := actual_haar_right
  letI : IsProbabilityMeasure haar.inv :=
    Measure.isProbabilityMeasure_map measurable_inv.aemeasurable
  exact ⟨normalized_left_unique _⟩

theorem invertNormal_preserving (N : ℕ+) (axis : Fin 4) (e : MLinks N axis) :
    MeasurePreserving (invertNormal N axis e) haar haar := by
  unfold invertNormal
  split
  · letI : Measure.IsInvInvariant haar := actual_haar_inv
    exact Measure.measurePreserving_inv haar
  · exact MeasurePreserving.id haar

/-- Reflection gives the measure-preserving change of the two independent
half variables to the SAME positive-half carrier at fixed G. -/
def reflectHalf (N : ℕ+) (axis : Fin 4) : PField N axis≃ᵐMField N axis :=
  (MeasurableEquiv.piCongrLeft (fun _ : MLinks N axis=>SU2) (minusPlusEquiv N axis).symm).trans
    (MeasurableEquiv.piCongrRight (invertNormal N axis))

theorem reflectHalf_preserving (N : ℕ+) (axis : Fin 4) :
    MeasurePreserving (reflectHalf N axis) (pHaar N axis) (mHaar N axis) := by
  have h₁ := measurePreserving_piCongrLeft (fun _ : MLinks N axis=>haar) (minusPlusEquiv N axis).symm
  have h₂ := measurePreserving_pi (fun _ : MLinks N axis=>haar) (fun _ : MLinks N axis=>haar)
    (invertNormal_preserving N axis)
  exact h₂.comp h₁

theorem reflectHalf_apply (N : ℕ+) (axis : Fin 4) (x : PField N axis) (e : MLinks N axis) :
    reflectHalf N axis x e=if e.val.val.2=axis then (x (minusPlusEquiv N axis e))⁻¹
      else x (minusPlusEquiv N axis e) := by
  by_cases he:e.val.val.2=axis <;> simp [reflectHalf,invertNormal,he,MeasurableEquiv.piCongrLeft,
    MeasurableEquiv.piCongrRight,Equiv.piCongrLeft]

/-- Reflection actually swaps x and y in the merged gauge configuration,
pointwise. The common boundary G is unchanged. -/
theorem reflect_merge {N : ℕ+} {axis : Fin 4}
    (G : BField N axis) (x y : PField N axis) :
    reflectGauge (N:=N) axis (merge G x (reflectHalf N axis y)) =
      merge G y (reflectHalf N axis x) := by
  funext e
  cases he:linkTag axis e
  · rw [reflectGauge_boundary (N:=N) axis _ e he]
    simp only [merge_boundary _ _ _ _ he]
  · let a : PLinks N axis := ⟨⟨e,by simp [he]⟩,he⟩
    let b : MLinks N axis := (minusPlusEquiv N axis).symm a
    have hb : b.val.val=reflectLink axis e := rfl
    have hbtag : linkTag axis (reflectLink axis e)=.minus := by rw [reflectLink_tag,he]; rfl
    have hm : merge G x (reflectHalf N axis y) (reflectLink axis e) =
        reflectHalf N axis y b := by
      rw [merge_minus G x _ _ hbtag]
      congr 1
    rw [reflectGauge,hm,merge_plus _ _ _ _ he,reflectHalf_apply]
    have hba : minusPlusEquiv N axis b=a := (minusPlusEquiv N axis).apply_symm_apply a
    have hbd : b.val.val.2=e.2 := rfl
    rw [hba,hbd]
    by_cases h:e.2=axis <;> simp [h,a]
  · let b : MLinks N axis := ⟨⟨e,by simp [he]⟩,by simp [he]⟩
    let a : PLinks N axis := minusPlusEquiv N axis b
    have hatag : linkTag axis (reflectLink axis e)=.plus := by rw [reflectLink_tag,he]; rfl
    have hp : merge G x (reflectHalf N axis y) (reflectLink axis e)=x a := by
      rw [merge_plus G x _ _ hatag]
      rfl
    rw [reflectGauge,hp,merge_minus _ _ _ _ he,reflectHalf_apply]

/-- The negative weight pulled back by the genuine reflected half links
is literally the same positive-slab Wilson+cutoff weight. Boundary is
unchanged and no shared face has been double counted. -/
theorem Wminus_reflected {N : ℕ+} {axis : Fin 4} (β : ℝ) {c : SU2→ℝ} (hc : IsCutoff c)
    (G : BField N axis) (y : PField N axis) : Wminus β c G (reflectHalf N axis y)=Wplus β c G y := by
  have h := slabWeight_reflect axis .plus β hc
    (merge G (fun _=>1) (reflectHalf N axis y))
  rw [reflect_merge G (fun _=>1) y] at h
  change slabWeight axis .plus β c (merge G y (reflectHalf N axis (fun _=>1)))=Wminus β c G (reflectHalf N axis y) at h
  have hp : slabWeight axis .plus β c (merge G y (reflectHalf N axis (fun _=>1))) =
      Wplus β c G y := by
    unfold Wplus
    apply slabWeight_agree
    intro e he
    rcases he with he|he
    · simp only [merge_boundary _ _ _ _ he]
    · simp only [merge_plus _ _ _ _ he]
  rw [hp] at h
  exact h.symm

/-- Actual target fine gauge weight on the common boundary with two
identical half-coordinate carriers after reflection. -/
theorem wilson_reflected_factor {N : ℕ+} {axis : Fin 4} (β : ℝ) {c : SU2→ℝ} (hc : IsCutoff c)
    (G : BField N axis) (x y : PField N axis) :
    wilsonWeight β c (merge G x (reflectHalf N axis y))=W0 β c G*Wplus β c G x*Wplus β c G y := by
  rw [weight_merge,Wminus_reflected β hc G y]

/-- Exact original weighted integral on two identical Haar half carriers.
Boundary G is integrated once and only once. No independent gauge
normalization, gauge fixing, or coarse effective Wilson substitution. -/
theorem integral_reflected_split {N : ℕ+} (axis : Fin 4) (β : ℝ) {c : SU2→ℝ} (hc : IsCutoff c)
    (f : GaugeField (N*2)→ℂ)
    (hf : Integrable (fun U=>(wilsonWeight β c U:ℂ)*f U) (gaugeMeasure (N*2))) :
    (∫ U,(wilsonWeight β c U:ℂ)*f U ∂gaugeMeasure (N*2)) =
      ∫ G, ∫ x, ∫ y, (W0 β c G:ℂ)*Wplus β c G x*Wplus β c G y*
        f (merge G x (reflectHalf N axis y)) ∂pHaar N axis ∂pHaar N axis ∂bHaar N axis := by
  rw [integral_weight_split axis β c f hf]
  apply integral_congr_ae
  filter_upwards with G
  apply integral_congr_ae
  filter_upwards with x
  rw [← (reflectHalf_preserving N axis).integral_comp' (fun y=>
    (W0 β c G:ℂ)*Wplus β c G x*Wminus β c G y*f (merge G x y))]
  simp_rw [Wminus_reflected β hc G]

#print axioms normalized_left_unique
#print axioms actual_haar_right
#print axioms actual_haar_inv
#print axioms minusPlusEquiv
#print axioms reflectHalf_preserving
#print axioms reflect_merge
#print axioms Wminus_reflected
#print axioms wilson_reflected_factor
#print axioms integral_reflected_split
end AuxBoundary
