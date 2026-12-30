import CorrectedConsumer

/-! Full arbitrary-joint positivity from the constructed compact-corrected
source: first approximate each product factor by the actual compact cutoff
(preserving its strict half and label), then use the proved unrestricted and
half-support preserving density on the SAME realized hierarchy. No agreement
of F with its artificial noncompact extension is assumed. -/
set_option autoImplicit false
noncomputable section
open scoped Topology SchwartzMap InnerProductSpace Matrix
open Filter Set Step18.Canonical Step17Prep.Product Step17Prep.Subset Step17Prep.Exponent Step17Prep.Log
open Step17Prep.Jet Step17Prep.JointDensity Step17Prep.JointDensity.Port Step17Prep.TranslationAverage YM.Analysis
namespace Step17Prep.JointRealization

/-- Compactification of one actual letter preserves label and its support. -/
def cutoffLetter (n : ℕ) (a : Letter) : Letter := ⟨a.label,compactCutoff n a.test⟩

def cutoffProduct (n : ℕ) (axis : Fin 4) (u : ℝ) (w : Half axis u) : CompactHalf axis u := by
  let v := w.val.map (cutoffLetter n)
  have hp : AllPositive axis u v := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    intro x hx
    exact w.property a ha x (compactCutoff_support_subset n a.test hx)
  have hc : compactWord v := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    exact compactCutoff_hasCompactSupport n a.test
  exact ⟨⟨v,hp⟩,hc⟩

/-- Recursive compact tests with the ORIGINAL dependent arity and labels. -/
def cutoffProfile : (w : List Letter) → ℕ → JointTest (arity w)
  | [],_ => emptyTest
  | a::w,n => schwartzTensor (compactCutoff n a.test) (cutoffProfile w n)

/-- Actual canonical word of the compactified list, no dependent label cast
or input-order substitution. -/
theorem cutoffProduct_word (w : List Letter) (n : ℕ) :
    toWord (w.map (cutoffLetter n)) = ⟨arity w,labels w,cutoffProfile w n⟩ := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have h := congrArg (fun q : Word => (⟨1+q.length,Fin.append (fun _=>a.label) q.labels,
      schwartzTensor (compactCutoff n a.test) q.test⟩ : Word)) ih
    exact h

theorem cutoffProfile_tendsto (w : List Letter) : Tendsto (cutoffProfile w) atTop (𝓝 (profile w)) := by
  induction w with
  | nil => exact tendsto_const_nhds
  | cons a w ih => exact schwartzTensor_tendsto (compactCutoff_tendsto a.test) ih

/-- Positivity on actual compact tagged product halfwords extends to ALL
actual product halfwords for the SAME continuous canonical hierarchy. -/
theorem productPSD_of_compact (S : Hierarchy) (axis : Fin 4) (u : ℝ)
    (h : NNKernel (fun w v : CompactHalf axis u =>
      halfGram S actualJointTensor targetLabelReflection axis u (toHalf w.val) (toHalf v.val))) :
    NNKernel (ProductKernel S axis u) := by
  let K (n : ℕ) (w v : Half axis u) :=
    halfGram S actualJointTensor targetLabelReflection axis u
      (toHalf (cutoffProduct n axis u w).val) (toHalf (cutoffProduct n axis u v).val)
  apply NNKernel.closed K (fun n=>h.titled (cutoffProduct n axis u))
  intro w v
  change Tendsto (fun n=>sourceGram S actualJointTensor targetLabelReflection axis u
    (toWord (w.val.map (cutoffLetter n))) (toWord (v.val.map (cutoffLetter n)))) atTop
    (𝓝 (sourceGram S actualJointTensor targetLabelReflection axis u (toWord w.val) (toWord v.val)))
  simp_rw [cutoffProduct_word]
  exact sourceGram_tendsto S targetLabelReflection axis u (labels w.val) (labels v.val)
    (cutoffProfile_tendsto w.val) (cutoffProfile_tendsto v.val)

/-- Full joint PSD receiver supplied with the actual compact-only source law.
No noncompact coefficient extension is part of the assumptions. -/
theorem fullPSD_of_compact_products (S : Hierarchy) (axis : Fin 4) (u : ℝ)
    (h : NNKernel (fun w v : CompactHalf axis u =>
      halfGram S actualJointTensor targetLabelReflection axis u (toHalf w.val) (toHalf v.val))) :
    NNKernel (halfGram S actualJointTensor targetLabelReflection axis u) :=
  jointPSD_of_product S axis u productDensity (productPSD_of_compact S axis u h)

/-- The final constructed corrected hierarchy has its full joint strict-half
reflection positivity from the actual finite physical laws, compact common
source limits and genuine regularity of the corrected compact coefficients.
No preexisting S' or PSD matching premise. Uniform global localized control
is still explicit, rather than inferred from compact-dependent constants. -/
theorem constructedConnectedJointPSD (S : Hierarchy) (axis : Fin 4) (u a0 : ℝ)
    (ha0 : 0<a0) (s : CompactAveragedZTwoStage a0 (wordEval S))
    (hF : ProfileLinear (actualCorrectedCoeff S a0))
    (hB : SourceLocalBounds (actualCorrectedCoeff S a0))
    (hU : UniformCompactControl (actualCorrectedCoeff S a0) hF hB)
    (hpos : NNKernel (halfGram S actualJointTensor targetLabelReflection axis u))
    (hdiag : ∀ p n v w,compactWord (v++w) → v≠[] → w≠[] → DisjointProfiles v w→
      (s.finite p n).delta (v++w)=0)
    (hreflect : ∀ p n w,compactWord w →
      (s.finite p n).delta (reflectList (reflectLetter axis u) w)=star ((s.finite p n).delta w)) :
    NNKernel (halfGram (realizedHierarchy (actualCorrectedCoeff S a0) hF hB hU)
        actualJointTensor targetLabelReflection axis u) :=
  fullPSD_of_compact_products _ axis u (constructedCompactConnectedPSD S axis u a0 ha0 s hF hB hU hpos hdiag hreflect)

/-- If real-displacement covariance is available on genuine compact product
words in the constructed hierarchy, only their density is needed for all
joint tests. This does not require any covariance of a chosen bookkeeping
extension outside compact profiles. -/
theorem hierarchyTranslation_compact (S : Hierarchy)
    (hP : ∀ (v : Paper.Space) (w : List Letter),compactWord w → wordEval S (w.map (translateLetter v))=wordEval S w) :
    HierarchyTranslationInvariant S := by
  intro k a f v
  let A := (S k a).comp (SchwartzMap.compSubConstCLM ℂ (fun _ : Fin k=>v))
  let B := S k a
  have he (p : JointTest k) (hp : p∈ProductSet k) : A p=B p := by
    obtain ⟨fs,hfs,hPprod⟩ := hp
    let w := productList a fs
    have hw : toWord w=⟨k,a,p⟩ := productList_word a fs p hPprod
    have hc : compactWord w := by
      intro b hb
      obtain ⟨j,hj⟩ := List.mem_ofFn.mp hb
      rw [←hj]
      exact lift_compact (fs j) (hfs j)
    have h := hP v w hc
    rw [product_wordEval_translate] at h
    change (fun z : Word=>S z.length z.labels (translateTest v z.test)) (toWord w)=
      (fun z : Word=>S z.length z.labels z.test) (toWord w) at h
    rw [hw] at h
    exact h
  have hspan : Submodule.span ℂ (ProductSet k) ≤ LinearMap.ker (A-B).toLinearMap := by
    apply Submodule.span_le.mpr
    intro p hp
    change A p-B p=0
    rw [he p hp,sub_self]
  have hc : IsClosed (LinearMap.ker (A-B).toLinearMap : Set (JointTest k)) := (A-B).isClosed_ker
  exact sub_eq_zero.mp (closure_minimal hspan hc ((productDensity k) f))

#print axioms productPSD_of_compact
#print axioms fullPSD_of_compact_products
#print axioms constructedConnectedJointPSD
#print axioms hierarchyTranslation_compact
end Step17Prep.JointRealization
