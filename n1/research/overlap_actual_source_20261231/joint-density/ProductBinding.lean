import HalfDensity
import ProductReflectionReindex

/-! Exact identification of donor one-point product functions with the
previous actual canonical `Letter` carrier and covariance on the same hierarchy. -/
set_option autoImplicit false
noncomputable section
open scoped Topology SchwartzMap BigOperators
open Filter Set Step18.Canonical Step17Prep.Product Step17Prep.TranslationAverage
namespace Step17Prep.JointDensity

/-- Fin 1 configuration and the actual physical point are linearly equivalent. -/
def oneCLE : Configuration 1 ≃L[ℝ] Paper.Space := ContinuousLinearEquiv.funUnique (Fin 1) ℝ Paper.Space

def liftOne (f : OneTest) : JointTest 1 := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ oneCLE f

@[simp] theorem liftOne_apply (f : OneTest) (x : Configuration 1) : liftOne f x = f (x 0) := rfl

theorem liftOne_positive (axis : Fin 4) (u : ℝ) (f : OneTest)
    (hf : ∀x∈tsupport f,u<x axis) (a : Paper.Field) :
    (Letter.mk a (liftOne f)).Positive axis u := by
  intro x hx
  have he : (⇑(liftOne f) : Configuration 1→ℂ) = fun y => f (y 0) := funext (liftOne_apply f)
  rw [he] at hx
  exact hf (x 0) (tsupport_comp_subset_preimage f (f:=fun y : Configuration 1 => y 0) (by fun_prop) hx)

/-- Use the literal dependent label order and the previously checked tensor
word, with no identification based on distinct labels. -/
def productList {k : ℕ} (a : Fin k → Paper.Field) (f : Fin k → OneTest) : List Letter :=
  List.ofFn (fun j => ⟨a j,liftOne (f j)⟩)

theorem productList_length {k : ℕ} (a : Fin k → Paper.Field) (f : Fin k → OneTest) :
    arity (productList a f) = k := by simp [productList]

theorem productList_nth {k : ℕ} (a : Fin k → Paper.Field) (f : Fin k → OneTest)
    (i : Fin (arity (productList a f))) :
    nth (productList a f) i = ⟨a (Fin.cast (productList_length a f) i),liftOne (f (Fin.cast (productList_length a f) i))⟩ := by
  simp [nth,productList]
  constructor <;> rfl

private theorem word_eq_of_profiles (w : List Letter) (k : ℕ) (a : Fin k→Paper.Field)
    (f : JointTest k) (h : arity w=k)
    (hl : ∀ i, labels w (Fin.cast h.symm i)=a i)
    (hf : ∀ x, profile w (fun j=>x (Fin.cast h j))=f x) : toWord w=⟨k,a,f⟩ := by
  subst k
  have ha : labels w=a := funext hl
  have hp : profile w=f := by ext x; exact hf x
  unfold toWord
  rw [ha,hp]

/-- The product list has literally the donor joint product profile and labels. -/
theorem productList_word {k : ℕ} (a : Fin k → Paper.Field) (f : Fin k → OneTest)
    (p : JointTest k) (hp : ∀ x,p x=∏j,f j (x j)) :
    toWord (productList a f) = ⟨k,a,p⟩ := by
  apply word_eq_of_profiles (productList a f) k a p (productList_length a f)
  · intro i
    rw [labels_nth,productList_nth]
    simp
  · intro x
    rw [profile_product,hp]
    simp only [productList_nth,liftOne_apply]
    exact Equiv.prod_comp (Fin.castOrderIso (productList_length a f)).toEquiv (fun j=>f j (x j))

theorem productList_positive {k : ℕ} (axis : Fin 4) (u : ℝ) (a : Fin k → Paper.Field)
    (f : Fin k → OneTest) (hf : ∀j x,x∈tsupport (f j) → u<x axis) :
    AllPositive axis u (productList a f) := by
  intro l hl
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp hl
  rw [← hi]
  exact liftOne_positive axis u (f i) (hf i) (a i)

/-- Every strict-half donor product is an actual tagged positive halfword,
with unchanged labels/test even at arity 0 or repeated labels. -/
theorem halfProduct_toHalf {k : ℕ} (axis : Fin 4) (u : ℝ) (a : Fin k → Paper.Field)
    (p : JointTest k) (hp : p∈HalfProductSet axis u k) :
    ∃ w : Half axis u, (toHalf w).val = ⟨k,a,p⟩ := by
  obtain ⟨f,_,hpos,hP⟩ := hp
  exact ⟨⟨productList a f,productList_positive axis u a f hpos⟩,productList_word a f p hP⟩

/-- The donor density statement, combined with matching product source
covariance, gives covariance of the *same* continuous canonical hierarchy.
No independent arbitrary-joint covariance premise. -/
theorem hierarchyTranslation_of_product (S : Hierarchy) (hD : ProductDensity)
    (hP : ∀ (v : Paper.Space) (w : List Letter), wordEval S (w.map (translateLetter v))=wordEval S w) :
    HierarchyTranslationInvariant S := by
  intro k a f v
  let A := (S k a).comp (SchwartzMap.compSubConstCLM ℂ (fun _ : Fin k=>v))
  let B := S k a
  have he (p : JointTest k) (hp : p∈ProductSet k) : A p=B p := by
    obtain ⟨fs,_,hfs⟩ := hp
    let w := productList a fs
    have hw : toWord w = ⟨k,a,p⟩ := productList_word a fs p hfs
    have h := hP v w
    rw [product_wordEval_translate] at h
    change (fun z : Word => S z.length z.labels (translateTest v z.test)) (toWord w) =
      (fun z : Word => S z.length z.labels z.test) (toWord w) at h
    rw [hw] at h
    exact h
  have hspan : Submodule.span ℂ (ProductSet k) ≤ LinearMap.ker (A-B).toLinearMap := by
    apply Submodule.span_le.mpr
    intro p hp
    change A p-B p=0
    rw [he p hp,sub_self]
  have hclosed : IsClosed (LinearMap.ker (A-B).toLinearMap : Set (JointTest k)) := (A-B).isClosed_ker
  have hh := closure_minimal hspan hclosed ((hD k) f)
  exact sub_eq_zero.mp hh

#print axioms productList_word
#print axioms halfProduct_toHalf
#print axioms hierarchyTranslation_of_product
end Step17Prep.JointDensity
