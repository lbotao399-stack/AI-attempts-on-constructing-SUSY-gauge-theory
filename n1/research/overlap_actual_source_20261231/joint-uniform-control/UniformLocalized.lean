import TranslatedJoint

/-! The actual constructed compact joint distribution, on each translated
partition cell, is the independently centred fixed-box Fourier series.
This identifies its local norm bound uniformly in all translates, and
feeds the exact previous Step16 global tempered extension premise. -/
set_option autoImplicit false
noncomputable section
open scoped Topology SchwartzMap BigOperators
open Filter Set Step18.Canonical Step16Joint Step17Prep.Product Step17Prep.Exponent
open Step17Prep.JointDensity Step17Prep.JointDensity.Port Step17Prep.JointRealization
namespace Step17Prep.JointUniform

theorem jointJet_continuous (k r : ℕ) : Continuous (jointJet k r : JointTest k→ℝ) :=
  Seminorm.continuous_finsetSup (fun i _=>(schwartz_withSeminorms ℂ (Configuration k) ℂ).continuous_seminorm (0,i))

/-- Literal compact Fourier sum pulled back to the independently translated
physical box. -/
def physicalPartial {k : ℕ} (v : Configuration k) (g : FlatTest (4*k))
    (t : Finset (Fin (4*k)→ℤ)) : compactTests k :=
  ⟨uncenterFlat v (partialModes (origin (4*k)) margin (by norm_num [margin]) g t),
    uncenter_compact v _ (partial_support g t)⟩

def physicalMode {k : ℕ} (v : Configuration k) (n : Fin (4*k)→ℤ) : compactTests k :=
  ⟨uncenterFlat v (modeTest (origin (4*k)) margin (by norm_num [margin]) n),
    uncenter_compact v _ (mode_support _ _ _ _)⟩

/-- The constructed compact distribution on the literal transported mode
is precisely the actual coefficient evaluator W_v, with no covariance
assumption on F. Each individual position is translated separately. -/
theorem compactKernel_mode (F : Coeff Letter) (hF : ProfileLinear F) (hB : SourceLocalBounds F)
    {k : ℕ} (a : Fin k→Paper.Field) (v : Configuration k) (n : Fin (4*k)→ℤ) :
    compactKernel F hF hB a (physicalMode v n)=movedMulti F hF a v (blockMode n) := by
  let g (j : Fin k) := movedOne (v j) (blockMode n j)
  have hg (j : Fin k) : HasCompactSupport (g j) := movedOne_compact _ _ (mode_compact (origin 4) margin (by norm_num [margin]) (positionBlock n j))
  rw [compactKernel_product F hF hB a g hg _ (uncenterMode_product v n),movedMulti_apply]
  congr 1

/-- Finite Fourier partial sums in actual canonical compact tests. -/
theorem physicalPartial_eq {k : ℕ} (v : Configuration k) (g : FlatTest (4*k))
    (t : Finset (Fin (4*k)→ℤ)) : physicalPartial v g t =
      ∑ n∈t,cubeCoeff (4*k) (origin (4*k)) n g • physicalMode v n := by
  apply Subtype.ext
  simp only [physicalPartial,partialModes,map_sum,map_smul,Submodule.coe_sum,Submodule.coe_smul,physicalMode]

/-- Genuine local distribution continuity on the one fixed compact support
containing the translated Fourier approximations (constant may depend on v
for this uniqueness argument; the final bound will not). -/
theorem compactKernel_tendsto {k : ℕ} (F : Coeff Letter) (hF : ProfileLinear F) (hB : SourceLocalBounds F)
    (a : Fin k→Paper.Field) (K : Set (Configuration k)) (hK : IsCompact K)
    {I : Type} {l : Filter I} (f : compactTests k) (fn : I→compactTests k)
    (hf : tsupport (f : JointTest k)⊆K) (hfn : ∀t,tsupport (fn t : JointTest k)⊆K)
    (ht : Tendsto (fun t=>(fn t : JointTest k)) l (𝓝 (f : JointTest k))) :
    Tendsto (fun t=>compactKernel F hF hB a (fn t)) l (𝓝 (compactKernel F hF hB a f)) := by
  obtain ⟨r,C,hC,hh⟩ := compactKernel_localBound F hF hB a K hK
  have hdiff : Tendsto (fun t=>(fn t : JointTest k)-(f : JointTest k)) l (𝓝 0) :=
    by simpa using ht.sub (tendsto_const_nhds (x:=(f : JointTest k)))
  have hjet : Tendsto (fun t=>jointJet k r ((fn t : JointTest k)-(f : JointTest k))) l (𝓝 0) :=
    by simpa [Function.comp_def] using (jointJet_continuous k r).continuousAt.tendsto.comp hdiff
  have hh0 : Tendsto (fun t=>C*jointJet k r ((fn t : JointTest k)-(f : JointTest k))) l (𝓝 0) :=
    by simpa using tendsto_const_nhds.mul hjet
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun t=>norm_nonneg _) ?_ hh0
  intro t
  rw [←map_sub]
  exact hh (fn t-f) ((tsupport_sub ((fn t : JointTest k) : Configuration k→ℂ) ((f : JointTest k) : Configuration k→ℂ)).trans (union_subset (hfn t) hf))

/-- Exact equality between the ALREADY constructed compact physical source
and the independently centred local Fourier kernel. This is proved from
their matching on actual products and the true Schwartz convergence of the
same Fourier partial sums, without any assumed transformed full hierarchy. -/
theorem compactKernel_center_series (F : Coeff Letter) (hF : ProfileLinear F) (hB : SourceLocalBounds F)
    {k : ℕ} (hk : 0<k) (a : Fin k→Paper.Field) (v : Configuration k) (f : compactTests k)
    (hf : ∀x∈tsupport (f : JointTest k),‖x-v‖≤2)
    (m : ℕ) (C : ℝ) (hC : 0≤C) (hW : BoxProductBound (movedMulti F hF a v) m C) :
    compactKernel F hF hB a f = boxKernel hk (movedMulti F hF a v) m C hC hW
      ⟨centerFlat v f.val, centerFlat_in_box v f.val hf⟩ := by
  let g : BoxTest (4*k) := ⟨centerFlat v f.val,centerFlat_in_box v f.val hf⟩
  let W := movedMulti F hF a v
  have hfix : uncenterFlat v g.val=f.val := uncenter_center v f.val
  have hfg : tsupport (f : JointTest k)⊆shiftedCube v := by
    rw [←hfix]
    exact uncenter_support v g.val (g.property.trans middle_in_closed)
  have hpartial (t : Finset (Fin (4*k)→ℤ)) : tsupport (physicalPartial v g.val t : JointTest k)⊆shiftedCube v :=
    uncenter_support v _ (partial_support g.val t)
  have hgsmall : ∀x∈Function.support g.val,∀i,origin (4*k) i+margin≤x i ∧ x i≤origin (4*k) i+1-margin := by
    intro x hx i
    have hz := abs_le.mp (g.property (subset_tsupport g.val hx) i)
    simp only [origin,margin]
    exact ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hg := partialModes_tendsto_pos (by omega : 0<4*k) (origin (4*k)) margin (by norm_num [margin])
    g.val (box_compact g) (g.property.trans middle_in_open) hgsmall
  have ht := (uncenterFlat v).continuous.continuousAt.tendsto.comp hg
  rw [hfix] at ht
  have hleft := compactKernel_tendsto F hF hB a (shiftedCube v) (shiftedCube_compact v) f
    (physicalPartial v g.val) hfg hpartial ht
  have hsum := (kernelTerm_summable hk W m C hC hW g).hasSum
  have he (t : Finset (Fin (4*k)→ℤ)) : compactKernel F hF hB a (physicalPartial v g.val t) =
      ∑ n∈t,kernelTerm W g n := by
    rw [physicalPartial_eq,map_sum]
    apply Finset.sum_congr rfl
    intro n hn
    rw [map_smul,compactKernel_mode]
    rfl
  exact tendsto_nhds_unique (hleft.congr' (Eventually.of_forall he)) hsum

/-- Genuine uniform translated-box product bound gives the exactly required
uniform localized joint bound for the constructed physical compact source.
The scale and Fourier constants are fixed, and every word position may have
its own unrelated centre. -/
theorem uniform_localized_bound (F : Coeff Letter) (hF : ProfileLinear F) (hB : SourceLocalBounds F)
    (hU : UniformTranslatedProductBound F) (k : ℕ) (a : Fin k→Paper.Field) :
    ∃ r : ℕ,∃ B : ℝ,0≤B ∧ ∀ n (f : JointTest k) (M : ℝ),0≤M →
      (∀j≤r,∀x, ‖iteratedFDeriv ℝ j (fun y=>partitionBump k n y*f y) x‖≤M) →
      ‖compactKernel F hF hB a (localize k n f)‖≤B*M := by
  by_cases hk : k=0
  · subst k
    refine ⟨0,‖F []‖,norm_nonneg _,?_⟩
    intro n f M hM hderiv
    rw [compactKernel_zero]
    change ‖F []*(localize 0 n f : JointTest 0) 0‖≤‖F []‖*M
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [localize_apply]
    simpa using hderiv 0 le_rfl (0:Configuration 0)
  · have hk' := Nat.pos_of_ne_zero hk
    let m := hU.order k a
    obtain ⟨C,hC,hW⟩ := movedMulti_boxBound F hF hU a
    obtain ⟨B,hB0,hbound⟩ := uniformKernel_bound k m hk' C hC
    let r := k*m+4*k+2
    let Q := (max 1 ‖(scaledFlat k fixedScale fixedScale_ne).symm.toContinuousLinearMap‖)^r
    have hQ : 0≤Q := by dsimp [Q]; positivity
    refine ⟨r,B*Q,mul_nonneg hB0 hQ,?_⟩
    intro n f M hM hderiv
    let v := translationCenter k n
    let g : compactTests k := localize k n f
    have hg : ∀x∈tsupport (g : JointTest k),‖x-v‖≤2 := localize_radius n f
    let p : BoxTest (4*k) := ⟨centerFlat v g.val,centerFlat_in_box v g.val hg⟩
    have hJ : jointJet k r g.val≤M := by
      apply Seminorm.finset_sup_apply_le hM
      intro j hj
      apply SchwartzMap.seminorm_le_bound ℂ 0 j _ hM
      intro x
      rw [pow_zero,one_mul]
      have he : (⇑g.val : Configuration k→ℂ) = fun y=>partitionBump k n y*f y := funext (localize_apply k n f)
      rw [he]
      exact hderiv j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) x
    change ‖compactKernel F hF hB a g‖ ≤ _
    rw [compactKernel_center_series F hF hB hk' a v g hg m C hC (hW v)]
    calc
      _ ≤ B*jetMax (4*k) r p.val := hbound _ (hW v) p
      _ ≤ B*(Q*jointJet k r g.val) := mul_le_mul_of_nonneg_left (centerFlat_jet r v g.val) hB0
      _ ≤ B*(Q*M) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJ hQ) hB0
      _ = _ := by ring

/-- The previous global-temperedness control is now DERIVED from a genuine
uniform independently translated product bound. No hypothetical joint
estimate remains in the interface; the physical product estimate is still
a separately exposed actual source condition. -/
def uniformControl (F : Coeff Letter) (hF : ProfileLinear F) (hB : SourceLocalBounds F)
    (hU : UniformTranslatedProductBound F) : UniformCompactControl F hF hB := by
  classical
  let h (k : ℕ) (a : Fin k→Paper.Field) := uniform_localized_bound F hF hB hU k a
  exact ⟨fun k a=>(h k a).choose,fun k a=>(h k a).choose_spec.choose,
    fun k a=>(h k a).choose_spec.choose_spec.1,fun k a=>(h k a).choose_spec.choose_spec.2⟩

/-- Actual realized hierarchy with global temperedness supplied by the
written product bound, not an independent arbitrary joint bound. -/
def uniformHierarchy (F : Coeff Letter) (hF : ProfileLinear F) (hB : SourceLocalBounds F)
    (hU : UniformTranslatedProductBound F) : Hierarchy :=
  realizedHierarchy F hF hB (uniformControl F hF hB hU)

theorem uniformHierarchy_word (F : Coeff Letter) (hF : ProfileLinear F) (hB : SourceLocalBounds F)
    (hU : UniformTranslatedProductBound F) (w : List Letter) (hw : Step17Prep.Jet.compactWord w) :
    wordEval (uniformHierarchy F hF hB hU) w=F w := realized_word_eval F hF hB _ w hw

#print axioms compactKernel_center_series
#print axioms uniform_localized_bound
#print axioms uniformControl
#print axioms uniformHierarchy_word
end Step17Prep.JointUniform
