import ScalarSubset
import SchwartzTensor
import TargetReflection

/-! Product-profile physical words built from actual Paper.Field labels and
single-position Schwartz profiles. The concrete joint tensors and support
proofs do not postulate a profile supplier. -/
set_option autoImplicit false
noncomputable section
namespace Step17Prep.Product
open Step18.Canonical
open scoped SchwartzMap Topology BigOperators

structure Letter where
  label : Paper.Field
  test : JointTest 1

def grade (a : Letter) : Bool := fieldOdd a.label

def arity : List Letter → ℕ
  | [] => 0
  | _::w => 1 + arity w

def labels : (w : List Letter) → Fin (arity w) → Paper.Field
  | [] => Fin.elim0
  | a::w => Fin.append (fun _ => a.label) (labels w)

def profile : (w : List Letter) → JointTest (arity w)
  | [] => emptyTest
  | a::w => schwartzTensor a.test (profile w)

def toWord (w : List Letter) : Word := ⟨arity w, labels w, profile w⟩

@[simp] theorem toWord_nil : toWord [] = emptyWord := rfl

def Letter.Positive (axis : Fin 4) (u : ℝ) (a : Letter) : Prop :=
  ∀ x ∈ tsupport a.test, u < x 0 axis

def AllPositive (axis : Fin 4) (u : ℝ) (w : List Letter) : Prop :=
  ∀ a ∈ w, Letter.Positive axis u a

/-- The ordered tensor profile is strictly in the same open half whenever its
actual factors are, with no within-half separation or distinctness requirement. -/
theorem toWord_positive (axis : Fin 4) (u : ℝ) (w : List Letter)
    (hw : AllPositive axis u w) : (toWord w).Positive axis u := by
  induction w with
  | nil => exact emptyWord_positive axis u
  | cons a w ih =>
    have ha := hw a (by simp)
    have htail : AllPositive axis u w := fun z hz => hw z (List.mem_cons_of_mem _ hz)
    intro x hx j
    change x ∈ tsupport (schwartzTensor a.test (profile w)) at hx
    have hx' : x ∈ tsupport (fun x : Configuration (1+arity w) =>
      a.test (fun i => x (Fin.castAdd (arity w) i)) * profile w (fun i => x (Fin.natAdd 1 i))) := by
      have he : (⇑(schwartzTensor a.test (profile w)) : Configuration (1+arity w) → ℂ) =
          (fun x => a.test (fun i => x (Fin.castAdd (arity w) i)) * profile w (fun i => x (Fin.natAdd 1 i))) :=
        funext (schwartzTensor_apply a.test (profile w))
      rwa [← he]
    have hl : (fun i : Fin 1 => x (Fin.castAdd (arity w) i)) ∈ tsupport a.test :=
      tsupport_comp_subset_preimage a.test
        (f := fun y : Configuration (1+arity w) => fun i : Fin 1 => y (Fin.castAdd (arity w) i))
        (by fun_prop) (tsupport_mul_subset_left hx')
    have ht : (fun i : Fin (arity w) => x (Fin.natAdd 1 i)) ∈ tsupport (profile w) :=
      tsupport_comp_subset_preimage (profile w)
        (f := fun y : Configuration (1+arity w) => fun i : Fin (arity w) => y (Fin.natAdd 1 i))
        (by fun_prop) (tsupport_mul_subset_right hx')
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · have h : i = 0 := Subsingleton.elim _ _
      subst i
      exact ha _ hl
    · exact ih htail _ ht i

abbrev Half (axis : Fin 4) (u : ℝ) := {w : List Letter // AllPositive axis u w}

def toHalf {axis : Fin 4} {u : ℝ} (w : Half axis u) : HalfWord axis u :=
  ⟨toWord w.val, toWord_positive axis u w.val w.property⟩

def empty (axis : Fin 4) (u : ℝ) : Half axis u := ⟨[],by simp [AllPositive]⟩
@[simp] theorem toHalf_empty (axis : Fin 4) (u : ℝ) :
    toHalf (empty axis u) = emptyHalfWord axis u := rfl

theorem allPositive_sublist {axis : Fin 4} {u : ℝ} {w s : List Letter}
    (hw : AllPositive axis u w) (h : s.Sublist w) : AllPositive axis u s :=
  fun a ha => hw a (h.subset ha)

/-- A subset's kept letters remain in the half. This is the actual canonical
test map, not a free output word selected after a Gram calculation. -/
def keptHalf {axis : Fin 4} {u : ℝ} (w : Half axis u)
    (p : {p // p ∈ Step17Prep.Subset.splits grade w.val}) : Half axis u :=
  ⟨p.val.kept, allPositive_sublist w.property
    (Step17Prep.Subset.split_sublists grade w.val p.val p.property).2⟩

/-- Actual product-word correction in the canonical positive-half carrier.
Each positional split is retained with its signed complex coefficient. -/
def canonicalCorrection {axis : Fin 4} {u : ℝ} (E : List Letter → ℂ)
    (w : Half axis u) : HalfWord axis u →₀ ℂ :=
  (((Step17Prep.Subset.splits grade w.val).attach).map (fun p =>
    Finsupp.single (toHalf (keptHalf w p)) (p.val.sign * E p.val.removed))).sum

@[simp] theorem canonicalCorrection_empty {axis : Fin 4} {u : ℝ} (E : List Letter → ℂ)
    (hE : E [] = 1) : canonicalCorrection E (empty axis u) = Finsupp.single (emptyHalfWord axis u) 1 := by
  simp [canonicalCorrection,empty,Step17Prep.Subset.splits,keptHalf,toHalf,emptyHalfWord,hE]

/-- The corrected coefficient is evaluated on the literal canonical subword
profile; Finsupp merges only equal-word output terms after every mask. -/
lemma canonicalCorrection_eval {axis : Fin 4} {u : ℝ} (E : List Letter → ℂ) (w : Half axis u)
    (ω : HalfWord axis u → ℂ) :
    (canonicalCorrection E w).sum (fun v c => c*ω v) =
      (((Step17Prep.Subset.splits grade w.val).attach).map (fun p =>
        p.val.sign*E p.val.removed*ω (toHalf (keptHalf w p)))).sum := by
  unfold canonicalCorrection
  generalize (Step17Prep.Subset.splits grade w.val).attach = l
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [Finsupp.sum_add_index' (h := fun v c => c*ω v) (fun _ => zero_mul _)
      (fun _ _ _ => add_mul _ _ _),Finsupp.sum_single_index (zero_mul _),ih]

#print axioms toWord_positive
#print axioms allPositive_sublist
#print axioms canonicalCorrection_empty
#print axioms canonicalCorrection_eval

/-- In the actual finite Target representation, every spin reflection row has
one nonzero entry. Its label and phase are not an arbitrary field relabeling. -/
def spinImage (axis α : Fin 4) : Fin 4 := if axis.val < 2 then (![2,3,0,1] : Fin 4 → Fin 4) α else α.rev

def reflectedLabel (axis : Fin 4) : Paper.Field → Paper.Field
  | .bilinear u => .bilinear (!u)
  | .strength ρ σ α => .strength ρ σ (spinImage axis α)

def reflectPhase (axis : Fin 4) (l : Paper.Field) : ℂ :=
  targetReflectionCoeff axis l (reflectedLabel axis l)

theorem targetSpin_row (axis α β : Fin 4) :
    targetSpinReflection axis α β = if β = spinImage axis α then
      targetSpinReflection axis α (spinImage axis α) else 0 := by
  rw [targetSpinReflection_explicit]
  fin_cases axis <;> fin_cases α <;> fin_cases β <;>
    simp [spinImage,targetSpinReflectionExplicit,Fin.rev]

theorem targetReflectionCoeff_row (axis : Fin 4) (l m : Paper.Field) :
    targetReflectionCoeff axis l m = if m = reflectedLabel axis l then reflectPhase axis l else 0 := by
  cases l <;> cases m <;> simp [reflectPhase,reflectedLabel,targetReflectionCoeff]
  case strength.strength ρ σ α r s β =>
    by_cases h : ρ=r ∧ σ=s
    · obtain ⟨rfl,rfl⟩ := h
      rw [targetSpin_row]
      by_cases hβ : β = spinImage axis α <;> simp [hβ]
    · have he : ¬ (r = ρ ∧ s = σ) := by tauto
      have hn : ¬ (r = ρ ∧ s = σ ∧ β = spinImage axis α) := by tauto
      simp only [h,hn,if_false]

/-- The physical single-position test includes the coefficient phase and the
anti-linear coordinate reflection; external reversal is separate. -/
def reflectLetter (axis : Fin 4) (u : ℝ) (a : Letter) : Letter :=
  ⟨reflectedLabel axis a.label, reflectPhase axis a.label • reflectedTest axis u a.test⟩

@[simp] theorem reflectLetter_grade (axis : Fin 4) (u : ℝ) (a : Letter) :
    grade (reflectLetter axis u a) = grade a := by
  cases a with
  | mk l f => cases l <;> rfl

/-- The actual product-profile source evaluation used in the correction. -/
def wordEval (S : Hierarchy) (w : List Letter) : ℂ := S (arity w) (labels w) (profile w)

#print axioms targetSpin_row
#print axioms targetReflectionCoeff_row
#print axioms reflectLetter_grade
end Step17Prep.Product
