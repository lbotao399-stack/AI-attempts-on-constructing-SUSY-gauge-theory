import HalfProfilePlant
import DirectionLinearity
/-! Actual compact jointly-smeared word derivative vectors, with
literal translation and generator signs. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped SchwartzMap Topology InnerProductSpace NNReal
open Filter Set LineDeriv
open Step18.Canonical Step19Prep.HeatCore Step19Prep.Actual
open Step19Prep.Spacetime Step19Prep.Generator Paper.CanonicalOS
namespace Step19Prep.WordMomentum

def totalDirection (k : ℕ) (d : Paper.Space) : Configuration k := fun _=>d

def directionTest {k : ℕ} (d : Paper.Space) (f : JointTest k) : JointTest k :=
  ∂_{totalDirection k d} f

theorem directionTest_fderiv {k : ℕ} (d : Paper.Space) (f : JointTest k) (x : Configuration k) :
    directionTest d f x = fderiv ℝ f x (totalDirection k d) :=
  SchwartzMap.lineDerivOp_apply_eq_fderiv _ _ _

/-- Derivative of a common displacement is the sum of the individual
insertion-coordinate derivatives, not just one insertion. -/
theorem directionTest_sum {k : ℕ} (d : Paper.Space) (f : JointTest k) :
    directionTest d f = ∑ j : Fin k, ∂_{(Pi.single j d : Configuration k)} f := by
  have he : totalDirection k d = ∑ j : Fin k, (Pi.single j d : Configuration k) := by
    funext j
    simp [totalDirection,Finset.sum_apply,Pi.single_apply]
  rw [directionTest,he,lineDerivOp_left_sum]

theorem directionTest_support {k : ℕ} (d : Paper.Space) (f : JointTest k) :
    tsupport (directionTest d f)⊆tsupport f :=
  SchwartzMap.tsupport_lineDerivOp_subset (totalDirection k d) f

def directionProfile {k : ℕ} {axis : Fin 4} {u : ℝ}
    (d : Paper.Space) (f : positiveProfiles k axis u) : positiveProfiles k axis u :=
  ⟨directionTest d f.val,fun x hx j=>f.property x (directionTest_support d f.val hx) j⟩

def wordProfile {axis : Fin 4} {u : ℝ} (w : HalfWord axis u) :
    positiveProfiles w.val.length axis u := ⟨w.val.test,w.property⟩

theorem profileWord_wordProfile {axis : Fin 4} {u : ℝ} (w : HalfWord axis u) :
    profileWord w.val.labels (wordProfile w)=w := by
  apply Subtype.ext
  rcases w with ⟨⟨k,a,f⟩,hw⟩
  rfl

def derivativeWord {axis : Fin 4} {u : ℝ} (d : Paper.Space) (w : HalfWord axis u) :
    HalfWord axis u := profileWord w.val.labels (directionProfile d (wordProfile w))

def derivativeCompactWord {axis : Fin 4} {u : ℝ} (d : Paper.Space) (w : CompactHalfWord axis u) :
    CompactHalfWord axis u :=
  ⟨derivativeWord d w.val,w.property.of_isClosed_subset (isClosed_tsupport _)
    (directionTest_support d w.val.val.test)⟩

/-- Directional difference quotient in literal joint test topology. -/
theorem joint_shift_slope {k : ℕ} (d : Paper.Space) (f : JointTest k) :
    Tendsto (fun t:ℝ=>(t:ℂ)⁻¹ • (translateTest (t • d) f-f))
      (𝓝[≠] 0) (𝓝 (-directionTest d f)) := by
  exact translate_slope_tendsto (totalDirection k d) f

variable {S : Hierarchy} {R : LabelReflection} {u : ℝ}
variable {G : YM.Kernel.Gram (halfGram S actualJointTensor R 3 u)}
variable {h : CorrelationInput 3 u (halfGram S actualJointTensor R 3 u)}
variable (F : TranslationFlow G h.translations)

def tangentProfile (w : HalfWord 3 u) (v : transverse 3) (t : ℝ) :
    positiveProfiles w.val.length 3 u :=
  ⟨translateTest (t • (v:Paper.Space)) w.val.test,
    w.val.positive_translate 3 u w.property (t • (v:Paper.Space)) (by rw [PiLp.smul_apply,v.property,smul_zero])⟩

theorem tangentProfile_word (w : HalfWord 3 u) (v : transverse 3) (t : ℝ) :
    profileWord w.val.labels (tangentProfile w v t)=spaceShift (t • v) w := rfl

/-- Use the actual fixed-label plant continuous linear map to transport
the Schwartz difference quotient to the strong Hilbert slope. -/
theorem tangent_plant_derivative (w : HalfWord 3 u) (v : transverse 3) :
    HasDerivAt (orbit F (v:Paper.Space) (G.plant w)) (-G.plant (derivativeWord v w)) 0 := by
  let a := w.val.labels
  let L := profilePlantCLM G a
  let q := fun t:ℝ=>(t:ℂ)⁻¹ • (tangentProfile w v t-wordProfile w)
  have hq : Tendsto q (𝓝[≠] 0) (𝓝 (-(directionProfile v (wordProfile w)))) := by
    apply tendsto_subtype_rng.mpr
    exact joint_shift_slope v w.val.test
  have hL := L.continuous.continuousAt.tendsto.comp hq
  have hw (t : ℝ) : orbit F (v:Paper.Space) (G.plant w) t=L (tangentProfile w v t) := by
    change translation F (t • (v:Paper.Space)) (G.plant w)=_
    rw [show t • (v:Paper.Space)=((t • v : transverse 3):Paper.Space) from rfl,translation_tangent,F.space_on_word]
    exact congrArg G.plant (tangentProfile_word w v t).symm
  have hzero : G.plant w=L (wordProfile w) :=
    congrArg G.plant (profileWord_wordProfile w).symm
  have he : (fun t=> L (q t))=(fun t:ℝ=>t⁻¹ • (orbit F (v:Paper.Space) (G.plant w) t-G.plant w)) := by
    funext t
    rw [hw,hzero]
    change L ((t:ℂ)⁻¹ • (tangentProfile w v t-wordProfile w))=_
    rw [map_smul,map_sub,←Complex.ofReal_inv]
    rfl
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  simp only [orbit_zero,zero_add]
  rw [←he]
  have hneg : L (-(directionProfile v (wordProfile w)))=-G.plant (derivativeWord v w) := by
    rw [map_neg]
    rfl
  simpa only [Function.comp_def,hneg] using hL

theorem compact_tangent_momentum (w : CompactHalfWord 3 u) (v : transverse 3) :
    ∃ x : (momentum F (v:Paper.Space)).domain,(x:G.H)=G.plant w.val ∧
      momentum F v x=Complex.I • G.plant (derivativeCompactWord v w).val := by
  let x : (momentum F (v:Paper.Space)).domain :=
    ⟨G.plant w.val,⟨_,tangent_plant_derivative F w.val v⟩⟩
  refine ⟨x,rfl,?_⟩
  rw [momentum_apply]
  change -Complex.I • deriv (orbit F (v:Paper.Space) (G.plant w.val)) 0=_
  rw [(tangent_plant_derivative F w.val v).deriv,smul_neg,neg_smul,neg_neg]
  rfl

theorem timeVector_coordinate (t : ℝ≥0) : timeVector 3 t=(t:ℝ) • coordinate 3 := by
  ext i
  by_cases hi : i=(3:Fin 4) <;> simp [timeVector,normalShift,coordinate,hi]

def normalProfile (w : HalfWord 3 u) (t : ℝ) : positiveProfiles w.val.length 3 u :=
  ⟨translateTest (timeVector 3 t.toNNReal) w.val.test,
    w.val.positive_translate 3 u w.property _ (by simp)⟩

theorem normal_plant_right_derivative (w : HalfWord 3 u) :
    HasDerivWithinAt (eOrbit F (G.plant w)) (-G.plant (derivativeWord (coordinate 3) w)) (Ici 0) 0 := by
  let a := w.val.labels
  let L := profilePlantCLM G a
  let q := fun t:ℝ=>(t:ℂ)⁻¹ • (normalProfile w t-wordProfile w)
  have hq : Tendsto q (𝓝[>] 0) (𝓝 (-(directionProfile (coordinate 3) (wordProfile w)))) := by
    apply tendsto_subtype_rng.mpr
    have h := (joint_shift_slope (coordinate 3) w.val.test).mono_left
      (nhdsWithin_mono _ (show Ioi (0:ℝ)⊆{0}ᶜ from fun t ht=>ne_of_gt ht))
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [q,normalProfile,Submodule.coe_smul,Submodule.coe_sub,wordProfile,timeVector_coordinate,
      Real.coe_toNNReal _ (le_of_lt ht)]
  have hL := L.continuous.continuousAt.tendsto.comp hq
  have hw (t : ℝ) : eOrbit F (G.plant w) t=L (normalProfile w t) := by
    unfold eOrbit
    rw [F.time_on_word]
    rfl
  have hzero : G.plant w=L (wordProfile w) :=
    congrArg G.plant (profileWord_wordProfile w).symm
  have he : (fun t=>L (q t))=(fun t:ℝ=>t⁻¹ • (eOrbit F (G.plant w) t-G.plant w)) := by
    funext t
    rw [hw,hzero]
    change L ((t:ℂ)⁻¹ • (normalProfile w t-wordProfile w))=_
    rw [map_smul,map_sub,←Complex.ofReal_inv]
    rfl
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  rw [Ici_sdiff_left]
  have hneg : L (-(directionProfile (coordinate 3) (wordProfile w)))=-G.plant (derivativeWord (coordinate 3) w) := by
    rw [map_neg]
    rfl
  have hLim : Tendsto (fun t=>L (q t)) (𝓝[>] 0) (𝓝 (-G.plant (derivativeWord (coordinate 3) w))) := by
    simpa only [Function.comp_def,hneg] using hL
  rw [he] at hLim
  change Tendsto (fun t=>slope (eOrbit F (G.plant w)) 0 t) _ _
  simpa only [slope,vsub_eq_sub,sub_zero,eOrbit_zero] using hLim

theorem compact_normal_generator (w : CompactHalfWord 3 u) :
    ∃ x : (generator F).domain,(x:G.H)=G.plant w.val ∧
      generator F x=G.plant (derivativeCompactWord (coordinate 3) w).val := by
  change ∃ x : (generator F).domain,(x:G.H)=G.plant w.val ∧
    generator F x=G.plant (derivativeWord (coordinate 3) w.val)
  simpa only [neg_neg] using domain_of_right_derivative F _ _ (normal_plant_right_derivative F w.val)

end Step19Prep.WordMomentum
