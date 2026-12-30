import ResidueAverage
import CoefficientTransport
import IntegerMeshCovariance

/-! Actual product-profile instance of Translations (2)--(5). The microscopic
scalar PC is constructed by the finite residue average, not supplied. The
physical inputs are C periodic on the coarse cell and Zns equivariant under
the microscopic translation, as written in (3),(4), plus C even and degree
zero absent. With the concrete profile action the corrected source is proved
microscopically invariant using the actual graded factorial exponential.
No covariance of a fixed auxiliary insertion, or of arbitrary joint contacts,
is inferred. -/
set_option autoImplicit false
noncomputable section
open Step18.Canonical Step17Prep.Product Step17Prep.Subset Step17Prep.Exponent
open Step17Prep.NoWrap Step17Prep
open scoped Topology SchwartzMap BigOperators
namespace Step17Prep.TranslationAverage

/-- Common shift of the actual one-position physical JointTest 1, retaining
its exact Paper.Field label. -/
def translateLetter (v : Paper.Space) (l : Letter) : Letter :=
  ⟨l.label, translateTest v l.test⟩

@[simp] theorem translateLetter_grade (v : Paper.Space) (l : Letter) :
    grade (translateLetter v l) = grade l := rfl

@[simp] theorem translateLetter_zero (l : Letter) : translateLetter 0 l = l := by
  cases l
  simp [translateLetter]

theorem translateLetter_add (v z : Paper.Space) (l : Letter) :
    translateLetter v (translateLetter z l) = translateLetter (v+z) l := by
  cases l
  simp [translateLetter,translateTest_add]

/-- Exact ordered product-profile action of a microscopic integer vector. -/
def productTranslation (a : ℝ) : Translation (List Letter) where
  act d w := w.map (translateLetter (meshVector a d))
  add d e w := by
    rw [List.map_map]
    simp [Function.comp_def,translateLetter_add,meshVector_add]
  zero w := by
    rw [meshVector_zero]
    have he : translateLetter 0 = id := funext translateLetter_zero
    rw [he,List.map_id]

/-- Construct the actual appended word in the canonical joint test carrier. -/
private def consWord (l : Letter) (w : Word) : Word :=
  ⟨1+w.length, Fin.append (fun _ => l.label) w.labels, schwartzTensor l.test w.test⟩

private theorem consWord_translate (v : Paper.Space) (l : Letter) (w : Word) :
    consWord (translateLetter v l) (w.translate v) = (consWord l w).translate v := by
  cases w
  simp [consWord,translateLetter,Word.translate,schwartzTensor_translate]

/-- Product-profile common shift is the literal `Word.translate` of the
actual concatenated joint Schwartz test, not merely a label permutation. -/
theorem product_toWord_translate (v : Paper.Space) (w : List Letter) :
    toWord (w.map (translateLetter v)) = (toWord w).translate v := by
  induction w with
  | nil => exact (Step19Prep.Actual.emptyWord_translate v).symm
  | cons l w ih =>
    change consWord (translateLetter v l) (toWord (w.map (translateLetter v))) = (consWord l (toWord w)).translate v
    rw [ih,consWord_translate]

/-- Evaluate the exact translated product profile in the canonical hierarchy;
no assumption that this hierarchy is already translation invariant. -/
theorem product_wordEval_translate (S : Hierarchy) (v : Paper.Space) (w : List Letter) :
    wordEval S (w.map (translateLetter v)) = S (arity w) (labels w) (translateTest v (profile w)) :=
  congrArg (fun z : Word => S z.length z.labels z.test) (product_toWord_translate v w)

/-- Two concrete physical source equivariance assertions, corresponding to
Translations (3),(4) before taking limits. -/
abbrev ProductCoarsePeriodic (a : ℝ) (M : ℕ+) (C : Coeff Letter) := CoarsePeriodic (productTranslation a) M C
abbrev ProductMicroInvariant (a : ℝ) (C : Coeff Letter) := MicroscopicallyInvariant (productTranslation a) C

/-- The exact normalized scalar average PC on product-profile coefficients. -/
def averagedScalar (a : ℝ) (M : ℕ+) (C : Coeff Letter) : Coeff Letter := avg (productTranslation a) M C

theorem averagedScalar_invariant (a : ℝ) (M : ℕ+) (C : Coeff Letter)
    (hC : ProductCoarsePeriodic a M C) : ProductMicroInvariant a (averagedScalar a M C) :=
  avg_invariant (productTranslation a) M C hC

/-- Same representative independence on the concrete source test carrier. -/
theorem averagedScalar_reps_independent (a : ℝ) (M : ℕ+) (C : Coeff Letter)
    (hC : ProductCoarsePeriodic a M C) (R : Residues M → IntegerVector)
    (hR : ∀ r,residue M (R r)=r) :
    avgWith (productTranslation a) M R C = averagedScalar a M C :=
  avgWith_independent (productTranslation a) M R (representative M) hR (residue_representative M) C hC

/-- Averaging preserves the two physical requirements on the subtracted
even positive-degree coefficient polynomial. -/
theorem averagedScalar_zero (a : ℝ) (M : ℕ+) (C : Coeff Letter) (hC : C []=0) :
    averagedScalar a M C []=0 := by simp [averagedScalar,avg,avgWith,productTranslation,hC]

theorem averagedScalar_even (a : ℝ) (M : ℕ+) (C : Coeff Letter) (hC : EvenCoeff grade C) :
    EvenCoeff grade (averagedScalar a M C) := by
  intro w hw
  by_contra he
  apply hw
  have hz (r : Residues M) : C ((productTranslation a).act (representative M r) w)=0 := by
    by_contra hne
    have h := hC _ hne
    change Even (oddCount grade (w.map (translateLetter (meshVector a (representative M r))))) at h
    rw [oddCount_map grade _ (translateLetter_grade _)] at h
    exact he h
  simp only [averagedScalar,avg,avgWith,hz,Finset.sum_const_zero,mul_zero]

private theorem invariant_pullback (a : ℝ) (d : IntegerVector) (F : Coeff Letter)
    (hF : ProductMicroInvariant a F) : pullback (translateLetter (meshVector a d)) F = F :=
  funext (hF d)

/-- Actual convolution invariance follows from microscopic invariance of its
factors and positional-mask grade preservation. -/
theorem product_conv_invariant (a : ℝ) (F G : Coeff Letter)
    (hF : ProductMicroInvariant a F) (hG : ProductMicroInvariant a G) :
    ProductMicroInvariant a (conv grade F G) := by
  intro d w
  exact congrFun ((pullback_conv grade (translateLetter (meshVector a d)) (translateLetter_grade _) F G).trans
    (by rw [invariant_pullback a d F hF, invariant_pullback a d G hG])) w

theorem product_neg_invariant (a : ℝ) (F : Coeff Letter) (hF : ProductMicroInvariant a F) :
    ProductMicroInvariant a (-F) := by
  intro d w
  change -(F ((productTranslation a).act d w)) = -(F w)
  rw [hF]

theorem product_actualExp_invariant (a : ℝ) (F : Coeff Letter) (hF : ProductMicroInvariant a F) :
    ProductMicroInvariant a (actualExp grade F) := by
  intro d w
  exact congrFun ((pullback_actualExp grade (translateLetter (meshVector a d)) (translateLetter_grade _) F).trans
    (by rw [invariant_pullback a d F hF])) w

/-- The earlier actual finite scalar replacement record, now with PC explicitly
constructed from the original physical C. No arbitrary averaged exponent or
independent evenness/zero-degree hypothesis on PC remains. -/
def averagedFiniteSource (a : ℝ) (M : ℕ+) (C Zns : Coeff Letter)
    (c0 : C []=0) (cEven : EvenCoeff grade C) : FiniteScalarSource grade where
  C := C
  PC := averagedScalar a M C
  Zns := Zns
  c0 := c0
  pc0 := averagedScalar_zero a M C c0
  cEven := cEven
  pcEven := averagedScalar_even a M C cEven

/-- The actual corrected source exp(-PC)*Zns is invariant under all microscopic
integer translations of the profiles, with only the physical scalar coarse
periodicity and nonscalar microscopic covariance as equivariance inputs. -/
theorem averagedFiniteSource_invariant (a : ℝ) (M : ℕ+) (C Zns : Coeff Letter)
    (c0 : C []=0) (cEven : EvenCoeff grade C)
    (hC : ProductCoarsePeriodic a M C) (hns : ProductMicroInvariant a Zns) :
    ProductMicroInvariant a (averagedFiniteSource a M C Zns c0 cEven).newSource := by
  exact product_conv_invariant a _ Zns
    (product_actualExp_invariant a _ (product_neg_invariant a _ (averagedScalar_invariant a M C hC))) hns

/-- Exact source correction and the new microscopic invariance in the same
finite source record; this is the actual exp(-PC) Zns=exp(C-PC) Z in (5),
not averaging the full integrated expectations. -/
theorem averagedFiniteSource_identity_and_invariant (a : ℝ) (M : ℕ+) (C Zns : Coeff Letter)
    (c0 : C []=0) (cEven : EvenCoeff grade C)
    (hC : ProductCoarsePeriodic a M C) (hns : ProductMicroInvariant a Zns) :
    let A := averagedFiniteSource a M C Zns c0 cEven
    A.newSource = conv grade (actualExp grade (C-averagedScalar a M C)) A.oldSource ∧
      ProductMicroInvariant a A.newSource := by
  dsimp only
  exact ⟨(averagedFiniteSource a M C Zns c0 cEven).correction_identity,
    averagedFiniteSource_invariant a M C Zns c0 cEven hC hns⟩

/-- The connected coefficient coboundary is the same literal scalar average,
so a later log proof can instantiate this without a freely chosen PC or PK. -/
theorem product_averaged_coboundary (a : ℝ) (M : ℕ+) (C K : Coeff Letter)
    (h : ∀ d w, K ((productTranslation a).act d w)-K w = C w-C ((productTranslation a).act d w)) :
    averagedScalar a M K-K=C-averagedScalar a M C :=
  averaged_coboundary (productTranslation a) M C K h

#print axioms translateLetter_grade
#print axioms productTranslation
#print axioms product_toWord_translate
#print axioms product_wordEval_translate
#print axioms averagedScalar_invariant
#print axioms averagedScalar_reps_independent
#print axioms averagedScalar_zero
#print axioms averagedScalar_even
#print axioms product_conv_invariant
#print axioms product_actualExp_invariant
#print axioms averagedFiniteSource_invariant
#print axioms averagedFiniteSource_identity_and_invariant
#print axioms product_averaged_coboundary
end Step17Prep.TranslationAverage
