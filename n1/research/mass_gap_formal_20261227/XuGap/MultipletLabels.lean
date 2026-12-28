import XuGap.MultipletSamples

/-!
# The even and odd parts of the same field on the original energy bands
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
namespace XuGap

variable {H L ι V τ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Group L] [TopologicalSpace L] [AddCommGroup V] [Module ℂ V]
    {S : JointSpectrum H} {X : ContinuumSector S L ι}
    {F : PointMultiplet X.fields.susy V τ}

/-- The labels only identify the two parity smears in the common local family.
Linearity of the point readings and the charge actions will follow by testing. -/
structure MultipletLabels (X : ContinuumSector S L ι)
    (F : PointMultiplet X.fields.susy V τ) where
  label : Bool → V → ι
  tests : ℕ → τ
  smear : ∀ n p v, F.smear (tests n) p v =
    (X.fields.smear (label p v) (pointProfile n).test).act

variable (a : MultipletLabels X F)

def MultipletLabels.block (p : Bool) (v : V) (E : ℝ) :=
  physicalPoint (X.fields.form (a.label p v)) E 0

theorem MultipletLabels.weak (p : Bool) (v : V) (E : ℝ) (x y : H) :
    Tendsto (fun n => ⟪((S.input E).includeBand x : H),
      (F.smear (a.tests n) p v ((S.input E).includeBand y) : H)⟫_ℂ)
        atTop (𝓝 ⟪x,a.block p v E y⟫_ℂ) := by
  rw [MultipletLabels.block,physicalPoint_element]
  simp only [a.smear]
  exact X.fields.point_sample _ _ _

theorem MultipletLabels.block_add (p : Bool) (v w : V) (E : ℝ) :
    a.block p (v+w) E = a.block p v E + a.block p w E := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [ContinuousLinearMap.add_apply,inner_add_right]
  refine tendsto_nhds_unique (a.weak p (v+w) E x y) ?_
  simpa only [map_add,LinearMap.add_apply,Submodule.coe_add,inner_add_right] using
    (a.weak p v E x y).add (a.weak p w E x y)

theorem MultipletLabels.block_smul (p : Bool) (c : ℂ) (v : V) (E : ℝ) :
    a.block p (c • v) E = c • a.block p v E := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [ContinuousLinearMap.smul_apply,inner_smul_right]
  refine tendsto_nhds_unique (a.weak p (c • v) E x y) ?_
  simpa only [map_smul,LinearMap.smul_apply,Submodule.coe_smul,inner_smul_right] using
    (a.weak p v E x y).const_mul c

def MultipletLabels.part (E : ℝ) (p : Bool) : V →ₗ[ℂ] H →L[ℂ] H where
  toFun v := a.block p v E
  map_add' v w := a.block_add p v w E
  map_smul' c v := a.block_smul p c v E

def MultipletLabels.read : V →ₗ[ℂ] ℝ → H →L[ℂ] H where
  toFun v E := a.part E false v + a.part E true v
  map_add' v w := by
    funext E
    simp only [map_add,Pi.add_apply]
    abel
  map_smul' c v := by
    funext E
    simp only [map_smul,Pi.smul_apply,RingHom.id_apply,smul_add]

theorem MultipletLabels.nested (v : V) {E T : ℝ} (h : E ≤ T) :
    S.cut E * a.read v T * S.cut E = a.read v E := by
  change S.cut E * (a.block false v T + a.block true v T) * S.cut E =
    a.block false v E + a.block true v E
  rw [mul_add,add_mul,MultipletLabels.block,MultipletLabels.block,
    MultipletLabels.block,MultipletLabels.block,physicalPoint_nested _ h,
    physicalPoint_nested _ h]

#print axioms XuGap.MultipletLabels.weak
#print axioms XuGap.MultipletLabels.block_add
#print axioms XuGap.MultipletLabels.block_smul
#print axioms XuGap.MultipletLabels.nested

end XuGap
