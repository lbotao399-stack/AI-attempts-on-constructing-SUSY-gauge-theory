import SourceLocalModulus

/-! The linearity required by the compact telescope is not an assumption on
a new arbitrary coefficient family: it follows for literal product-profile
evaluation of a canonical joint hierarchy, and for the finite subtracted
source from the original separately linear coefficient assignments. -/
set_option autoImplicit false
noncomputable section
namespace Step17Prep.Jet
open Step18.Canonical Step17Prep.Product Step17Prep.Exponent Step17Prep.Log
open Step17Prep.TranslationAverage Step17Prep.JointDensity
open scoped SchwartzMap Topology BigOperators

/-- Tensoring by an unchanged left factor is a genuine complex linear map. -/
def tensorRight {k l : ℕ} (f : JointTest k) : JointTest l →ₗ[ℂ] JointTest (k+l) where
  toFun g := schwartzTensor f g
  map_add' g h := by ext x; simp [schwartzTensor_apply,mul_add]
  map_smul' c g := by ext x; simp [schwartzTensor_apply,smul_eq_mul,mul_left_comm]

/-- Tensoring by an unchanged right factor is a genuine complex linear map. -/
def tensorLeft {k l : ℕ} (g : JointTest l) : JointTest k →ₗ[ℂ] JointTest (k+l) where
  toFun f := schwartzTensor f g
  map_add' f h := by ext x; simp [schwartzTensor_apply,add_mul]
  map_smul' c f := by ext x; simp [schwartzTensor_apply,smul_eq_mul,mul_assoc]

def slotSize (pre post : List Letter) : ℕ :=
  match pre with
  | [] => 1+arity post
  | _::w => 1+slotSize w post

def slotLabels (pre post : List Letter) (a : Paper.Field) : Fin (slotSize pre post) → Paper.Field :=
  match pre with
  | [] => Fin.append (fun _ => a) (labels post)
  | b::w => Fin.append (fun _ => b.label) (slotLabels w post a)

def slotMap (pre post : List Letter) : JointTest 1 →ₗ[ℂ] JointTest (slotSize pre post) :=
  match pre with
  | [] => tensorLeft (profile post)
  | b::w => (tensorRight b.test).comp (slotMap w post)

/-- Literally the original canonical word with exactly one chosen profile
varied, with the same arity/order/field labels in both summands. -/
theorem toWord_slot (pre post : List Letter) (a : Paper.Field) (f : JointTest 1) :
    toWord (pre++⟨a,f⟩::post) =
      ⟨slotSize pre post,slotLabels pre post a,slotMap pre post f⟩ := by
  induction pre with
  | nil => rfl
  | cons b w ih =>
    have h := congrArg (fun q : Word =>
      (⟨1+q.length,Fin.append (fun _ => b.label) q.labels,schwartzTensor b.test q.test⟩ : Word)) ih
    exact h

theorem wordEval_profileLinear (S : Hierarchy) : ProfileLinear (wordEval S) := by
  have he (pre post : List Letter) (a : Paper.Field) (f : JointTest 1) :
      wordEval S (pre++⟨a,f⟩::post) = S (slotSize pre post) (slotLabels pre post a) (slotMap pre post f) :=
    congrArg (fun w : Word => S w.length w.labels w.test) (toWord_slot pre post a f)
  constructor
  · intro pre post a f g
    rw [he,he,he,map_add,map_add]
  · intro pre post a c f
    rw [he,he,map_smul,map_smul,smul_eq_mul]

theorem neg_profileLinear {F : Coeff Letter} (h : ProfileLinear F) : ProfileLinear (-F) := by
  constructor
  · intro pre post a f g
    simp only [Pi.neg_apply,h.add,neg_add]
  · intro pre post a c f
    simp only [Pi.neg_apply,h.smul,mul_neg]

/-- Actual finite source Z=e^{-C}⋆Zns, on its exact prescribed label list and
actual signs, is separately linear if the original physical coefficient
assignments are separately linear. No bounds on unattached C are inferred. -/
theorem oldSource_profileLinear (A : FiniteScalarSource grade)
    (hC : ProfileLinear A.C) (hns : ProfileLinear A.Zns) :
    ProfileLinear A.oldSource :=
  correction_profileLinear (neg_profileLinear hC) hns

/-- Same two-stage physical data can use the finite input assignments instead
of independent profile linearity of Z. -/
theorem CompactShiftedZLimit.ofFinite (a0 : ℝ) (A : ℕ → FiniteScalarSource grade)
    (Z : Coeff Letter) (hC : ∀ n,ProfileLinear (A n).C)
    (hns : ∀ n,ProfileLinear (A n).Zns)
    (hj : LocalJetFamily (fun n => (A n).oldSource))
    (hp : ∀ w,compactWord w → ∀ x∈cell a0,Filter.Tendsto
      (fun n => translatedCoeff (A n).oldSource x w) Filter.atTop (𝓝 (translatedCoeff Z x w))) :
    CompactShiftedZLimit a0 (fun n => (A n).oldSource) Z where
  linear := fun n => oldSource_profileLinear (A n) (hC n) (hns n)
  jets := hj
  point := hp

/-- Outer-volume source family can instead be the very same actual continuous
canonical hierarchy at every period; its slot linearity is not a new supplier. -/
theorem CompactShiftedZLimit.ofHierarchy (a0 : ℝ) (Sn : ℕ → Hierarchy) (S : Hierarchy)
    (hj : LocalJetFamily (fun n => wordEval (Sn n)))
    (hp : ∀ w,compactWord w → ∀ x∈cell a0,Filter.Tendsto
      (fun n => translatedCoeff (wordEval (Sn n)) x w) Filter.atTop (𝓝 (translatedCoeff (wordEval S) x w))) :
    CompactShiftedZLimit a0 (fun n => wordEval (Sn n)) (wordEval S) where
  linear := fun n => wordEval_profileLinear (Sn n)
  jets := hj
  point := hp

#print axioms toWord_slot
#print axioms wordEval_profileLinear
#print axioms oldSource_profileLinear
#print axioms CompactShiftedZLimit.ofFinite
#print axioms CompactShiftedZLimit.ofHierarchy
end Step17Prep.Jet
