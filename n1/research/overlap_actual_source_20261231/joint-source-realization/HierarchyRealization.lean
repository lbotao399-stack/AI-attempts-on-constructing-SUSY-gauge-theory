import CompactRealization
import ActualSourceLinearity

/-! Global compact distribution matching for actual ordered product words,
then the existing Step16 tempered extension under its genuine uniform
localized bound. No assumed corrected hierarchy S' remains. -/
set_option autoImplicit false
noncomputable section
open scoped Topology SchwartzMap BigOperators
open Filter Set Step18.Canonical Step17Prep.Product Step17Prep.Exponent
open Step17Prep.JointDensity Step17Prep.JointDensity.Port Step17Prep.Jet
open Step16Joint Step18Prep
namespace Step17Prep.JointRealization

def unliftOne (f : JointTest 1) : OneTest := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ oneCLE.symm f

@[simp] theorem lift_unlift (f : JointTest 1) : liftOne (unliftOne f)=f := by
  ext x
  change f (oneCLE.symm (oneCLE x))=f x
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem unlift_compact (f : JointTest 1) (hf : HasCompactSupport f) : HasCompactSupport (unliftOne f) :=
  hf.comp_homeomorph oneCLE.symm.toHomeomorph

theorem lift_compact (f : OneTest) (hf : HasCompactSupport f) : HasCompactSupport (liftOne f) :=
  hf.comp_homeomorph oneCLE.toHomeomorph

/-- Exact one-point factors of the ACTUAL product list in its positional
order, with unchanged physical field labels. -/
def factors (w : List Letter) : Fin (arity w)→OneTest := fun j=>unliftOne (nth w j).test

theorem productList_factors (w : List Letter) : productList (labels w) (factors w)=w := by
  have he : productList (labels w) (factors w)=List.ofFn (nth w) := by
    unfold productList factors
    congr 1
    funext j
    rw [labels_nth,lift_unlift]
  rw [he]
  apply List.ext_get
  · simp
  · intro n h1 h2
    simp [nth]

theorem nth_mem_word (w : List Letter) (i : Fin (arity w)) : nth w i ∈ w := List.get_mem _ _

theorem factors_compact (w : List Letter) (hw : compactWord w) : ∀j,HasCompactSupport (factors w j) :=
  fun j=>unlift_compact _ (hw (nth w j) (nth_mem_word w j))

theorem actual_profile_product (w : List Letter) (x : Configuration (arity w)) :
    profile w x=∏j,factors w j (x j) := by
  rw [profile_product]
  apply Finset.prod_congr rfl
  intro i hi
  change (nth w i).test (fun _ =>x i)=(nth w i).test (oneCLE.symm (x i))
  congr 1

/-- All compact component profiles imply actual concatenated joint test is
compact, without a collision exclusion. -/
theorem compact_profile (w : List Letter) (hw : compactWord w) : HasCompactSupport (profile w) := by
  let K : Set (Configuration (arity w)) := univ.pi (fun j=>tsupport (factors w j))
  have hK : IsCompact K := isCompact_univ_pi (fun j=>(factors_compact w hw j).isCompact)
  apply HasCompactSupport.of_support_subset_isCompact hK
  intro x hx j hj
  apply subset_tsupport _
  by_contra hn
  exact hx (by rw [actual_profile_product]; exact Finset.prod_eq_zero (Finset.mem_univ j) (Function.notMem_support.mp hn))

/-- Exact compact source evaluation of every actual ordered compact word.
This binds the newly constructed local kernel to the physical coefficient
family on its true word/profile list, not merely unlabeled product data. -/
theorem compactKernel_word (F : Coeff Letter) (hF : ProfileLinear F) (hB : SourceLocalBounds F)
    (w : List Letter) (hw : compactWord w) :
    compactKernel F hF hB (labels w) ⟨profile w,compact_profile w hw⟩=F w := by
  have h := compactKernel_product F hF hB (labels w) (factors w) (factors_compact w hw)
    ⟨profile w,compact_profile w hw⟩ (actual_profile_product w)
  rw [productList_factors] at h
  exact h

/-- The extra physical input for extending the constructed compact joint
functional to a tempered hierarchy. It is explicitly uniform over all
translated partition boxes, unlike the per-compact-set product bounds. -/
structure UniformCompactControl (F : Coeff Letter) (hF : ProfileLinear F) (hB : SourceLocalBounds F) where
  order : (k : ℕ) → (Fin k→Paper.Field) → ℕ
  constant : (k : ℕ) → (Fin k→Paper.Field) → ℝ
  nonneg : ∀ k a,0≤constant k a
  localized : ∀ k a n (f : JointTest k) (M : ℝ),0≤M →
    (∀ j≤order k a,∀ x, ‖iteratedFDeriv ℝ j (fun y=>partitionBump k n y*f y) x‖≤M) →
    ‖compactKernel F hF hB a (localize k n f)‖≤constant k a*M

/-- Feed the CONSTRUCTED compact linear maps to the exact Step16 extension
receiver. The uniform localized bound is a separately exposed physical input. -/
def realizedData (F : Coeff Letter) (hF : ProfileLinear F) (hB : SourceLocalBounds F)
    (hU : UniformCompactControl F hF hB) : Step16CompactData where
  limit k a := compactKernel F hF hB a
  order := hU.order
  constant := hU.constant
  nonneg := hU.nonneg
  localized := hU.localized

def realizedHierarchy (F : Coeff Letter) (hF : ProfileLinear F) (hB : SourceLocalBounds F)
    (hU : UniformCompactControl F hF hB) : Hierarchy := (realizedData F hF hB hU).hierarchy

/-- Exact product agreement of the constructed tempered joint hierarchy
with actual compact source coefficients, as needed by compact connected
correction limits and PSD. No equality at unphysical noncompact words is
imposed or inferred. -/
theorem realized_word_eval (F : Coeff Letter) (hF : ProfileLinear F) (hB : SourceLocalBounds F)
    (hU : UniformCompactControl F hF hB) (w : List Letter) (hw : compactWord w) :
    wordEval (realizedHierarchy F hF hB hU) w = F w := by
  unfold wordEval realizedHierarchy
  rw [(realizedData F hF hB hU).hierarchy_agrees (arity w) (labels w) ⟨profile w,compact_profile w hw⟩]
  exact compactKernel_word F hF hB w hw

/-- There is at most one full continuous canonical hierarchy matching a
fixed compact product coefficient family, by the actual proved product
density theorem. Thus a compatible realization is not a new arbitrary S'. -/
theorem hierarchy_unique (S T : Hierarchy)
    (h : ∀w,compactWord w→wordEval S w=wordEval T w) : S=T := by
  funext k a
  apply ContinuousLinearMap.ext
  intro f
  let A := S k a
  let B := T k a
  have hp (p : JointTest k) (hm : p∈ProductSet k) : A p=B p := by
    obtain ⟨g,hg,hP⟩ := hm
    let w := productList a g
    have hw : compactWord w := by
      intro b hb
      obtain ⟨j,hj⟩ := List.mem_ofFn.mp hb
      rw [←hj]
      exact lift_compact (g j) (hg j)
    have he := h w hw
    change (fun z : Word=>S z.length z.labels z.test) (toWord w)=
      (fun z : Word=>T z.length z.labels z.test) (toWord w) at he
    rw [productList_word a g p hP] at he
    exact he
  have hspan : Submodule.span ℂ (ProductSet k) ≤ LinearMap.ker (A-B).toLinearMap := by
    apply Submodule.span_le.mpr
    intro p hm
    change A p-B p=0
    rw [hp p hm,sub_self]
  have hc : IsClosed (LinearMap.ker (A-B).toLinearMap : Set (JointTest k)) := (A-B).isClosed_ker
  exact sub_eq_zero.mp (closure_minimal hspan hc ((productDensity k) f))

/-- Uniqueness of the constructed full hierarchy even if a different proof
of uniform local bounds is used. -/
theorem realizedHierarchy_unique (F : Coeff Letter) (hF : ProfileLinear F) (hB : SourceLocalBounds F)
    (hU : UniformCompactControl F hF hB) (S : Hierarchy)
    (hmatch : ∀w,compactWord w→wordEval S w=F w) :
    S=realizedHierarchy F hF hB hU :=
  hierarchy_unique _ _ (fun w hw=>(hmatch w hw).trans (realized_word_eval F hF hB hU w hw).symm)

#print axioms compactKernel_word
#print axioms realizedHierarchy
#print axioms realized_word_eval
#print axioms hierarchy_unique
#print axioms realizedHierarchy_unique
end Step17Prep.JointRealization
