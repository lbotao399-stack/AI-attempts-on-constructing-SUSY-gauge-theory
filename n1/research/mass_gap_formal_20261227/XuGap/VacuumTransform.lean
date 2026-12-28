import XuGap.VacuumMotion

/-!
# Field covariance on the two parity components and the bounded vacuum columns
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap

variable {H L ι V τ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Group L] [TopologicalSpace L] [AddCommGroup V] [Module ℂ V]
    {S : JointSpectrum H} {X : ContinuumSector S L ι}
    {F : PointMultiplet X.fields.susy V τ} (a : MultipletLabels X F)
    {E : ℝ}

/-- A coordinate identity for the Lorentz action on field labels, at the fixed
spacetime origin. No transformation of a measure or a spectral vector is input. -/
def MultipletLabels.Transforms (g : L) (v w : V) : Prop :=
  ∀ p : Bool, ∀ x y : S.resolution.smooth,
    (X.mix g (a.label p v)).sum
      (fun j c => c * (X.fields.form j).read 0 x y) =
    (X.fields.form (a.label p w)).read 0 x y

variable {g : L} {v w : V} {T : ℝ}

theorem MultipletLabels.transformed_value (h : a.Transforms g v w) (p : Bool)
    (x y : S.resolution.smooth) :
    (X.fields.form (a.label p v)).read 0 x y =
      (X.fields.form (a.label p w)).read 0 (X.action.transform g x)
        (X.action.transform g y) := by
  rw [X.transform g (a.label p v) 0 x y,map_zero]
  exact h p _ _

theorem MultipletLabels.field_element (he : 0 ≤ E) (v : V) (x : H) :
    ⟪x,a.vector E v⟫_ℂ =
      (X.fields.form (a.label false v)).read 0 ((S.input E).includeBand x) X.fields.vacuum +
      (X.fields.form (a.label true v)).read 0 ((S.input E).includeBand x) X.fields.vacuum := by
  have ho : (S.input E).includeBand X.fields.vacuum = X.fields.vacuum :=
    Subtype.ext (S.cut_ground X.ground he)
  change ⟪x,(a.block false v E + a.block true v E) X.fields.vacuum⟫_ℂ = _
  rw [ContinuousLinearMap.add_apply,inner_add_right,MultipletLabels.block,
    MultipletLabels.block,physicalPoint_element,physicalPoint_element,ho]

theorem MultipletLabels.transformed_element (h : a.Transforms g v w)
    (he : 0 ≤ E) (ht : 0 ≤ T) {x : H} (hx : S.cut E x = x)
    (hy : S.cut T ((X.action.motion g).W x) = (X.action.motion g).W x) :
    ⟪x,a.vector E v⟫_ℂ = ⟪(X.action.motion g).W x,a.vector T w⟫_ℂ := by
  have ho : X.action.transform g X.fields.vacuum = X.fields.vacuum :=
    Subtype.ext (X.fixed g)
  have hm : X.action.transform g ((S.input E).includeBand x) =
      (S.input T).includeBand ((X.action.motion g).W x) := by
    apply Subtype.ext
    change (X.action.motion g).W (S.cut E x) = S.cut T ((X.action.motion g).W x)
    rw [hx,hy]
  rw [a.field_element he,a.field_element ht,a.transformed_value h false,
    a.transformed_value h true,ho,hm]

theorem MultipletLabels.transformed_event (h : a.Transforms g v w)
    (he : 0 ≤ E) (ht : 0 ≤ T) {s : Set Momentum} (hs : MeasurableSet s)
    (hb : X.action.four g ⁻¹' s ⊆ belowEnergy E) (hc : s ⊆ belowEnergy T) :
    (X.action.motion g).W (S.select (X.action.four g ⁻¹' s) (a.vector E v)) =
      S.select s (a.vector T w) := by
  let U := (X.action.motion g).W
  have hm := hs.preimage (X.action.four g).measurable
  apply ext_inner_left ℂ
  intro y
  obtain ⟨x,rfl⟩ := U.surjective y
  change ⟪(X.action.motion g).W x,_⟫_ℂ = ⟪(X.action.motion g).W x,_⟫_ℂ
  rw [LinearIsometryEquiv.inner_map_map,← S.select_hermitian hm,← S.select_hermitian hs,
    X.action.four_select g hs]
  refine a.transformed_element h he ht (S.select_in hm hb x) ?_
  rw [← X.action.four_select g hs,S.select_in hs hc]

#print axioms XuGap.MultipletLabels.transformed_value
#print axioms XuGap.MultipletLabels.field_element
#print axioms XuGap.MultipletLabels.transformed_element
#print axioms XuGap.MultipletLabels.transformed_event

end XuGap
