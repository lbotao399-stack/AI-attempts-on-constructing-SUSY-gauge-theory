import ProductCorrection

/-! Close the dependent product-profile reflection/concatenation adapter.
All indices are honest finite positions; proof irrelevance of Fin bounds and
Schwartz properties is used, not an invented positional profile identification. -/
set_option autoImplicit false
noncomputable section
namespace Step17Prep.Product
open Step18.Canonical Step17Prep.Subset
open scoped BigOperators SchwartzMap

@[simp] theorem arity_length (w : List Letter) : arity w = w.length := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [arity,ih,Nat.add_comm]

def nth (w : List Letter) (i : Fin (arity w)) : Letter :=
  w.get (Fin.cast (arity_length w) i)

@[simp] theorem nth_cons_left (a : Letter) (w : List Letter) (i : Fin 1) :
    nth (a::w) (Fin.castAdd (arity w) i) = a := by
  have h : i = 0 := Subsingleton.elim _ _
  subst i
  rfl
@[simp] theorem nth_cons_right (a : Letter) (w : List Letter) (i : Fin (arity w)) :
    nth (a::w) (Fin.natAdd 1 i) = nth w i := by
  have hi : i.val < w.length := by simpa using i.isLt
  have hc : 1+i.val < (a::w).length := by simp only [List.length_cons]; omega
  unfold nth
  change (a::w)[1+i.val] = w[i.val]
  have hci : i.val+1 < (a::w).length := by simp only [List.length_cons]; omega
  calc
    _ = (a::w).get ⟨i.val+1,hci⟩ := by
      change (a::w).get ⟨1+i.val,hc⟩ = _
      congr 1
      exact Fin.ext (Nat.add_comm _ _)
    _ = _ := List.get_cons_succ

@[simp] theorem labels_nth (w : List Letter) (i : Fin (arity w)) :
    labels w i = (nth w i).label := by
  induction w with
  | nil => exact Fin.elim0 i
  | cons a w ih =>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [labels]
    · simp [labels,ih]

/-- The recursive Schwartz tensor has exactly the ordinary ordered product
profile in the finite configuration space. -/
theorem profile_product (w : List Letter) (x : Configuration (arity w)) :
    profile w x = ∏ i : Fin (arity w), (nth w i).test (fun _ => x i) := by
  induction w with
  | nil =>
    change emptyTest (x : Configuration 0) = ∏ i : Fin 0, (nth [] i).test (fun _ => x i)
    rw [Fin.prod_univ_zero]
    rfl
  | cons a w ih =>
    change (schwartzTensor a.test (profile w)) (x : Configuration (1+arity w)) =
      ∏ i : Fin (1+arity w), (nth (a::w) i).test (fun _ => x i)
    rw [schwartzTensor_apply,Fin.prod_univ_add,Fin.prod_univ_one]
    rw [ih]
    simp only [nth_cons_left,nth_cons_right]
    congr 1
    congr 1
    funext i
    have h : i = 0 := Subsingleton.elim _ _
    rw [h]

@[simp] theorem arity_append (w v : List Letter) : arity (w++v) = arity w + arity v := by simp
@[simp] theorem arity_reflect (r : Letter → Letter) (w : List Letter) : arity (reflectList r w) = arity w := by simp [reflectList]

/-- Transport of an index into the left/right parts of the appended list. -/
theorem nth_append_left (w v : List Letter) (i : Fin (arity w)) :
    nth (w++v) (Fin.cast (arity_append w v).symm (Fin.castAdd (arity v) i)) = nth w i := by
  unfold nth
  change (w++v)[i.val] = w[i.val]
  exact List.getElem_append_left (by simpa using i.isLt)

theorem nth_append_right (w v : List Letter) (i : Fin (arity v)) :
    nth (w++v) (Fin.cast (arity_append w v).symm (Fin.natAdd (arity w) i)) = nth v i := by
  have hi : i.val < v.length := by simpa using i.isLt
  have ht : arity w+i.val < (w++v).length := by simp [hi]
  unfold nth
  change (w++v)[arity w+i.val] = v[i.val]
  rw [List.getElem_append_right (by simp : w.length ≤ arity w+i.val)]
  simp

theorem nth_reflect (r : Letter → Letter) (w : List Letter) (i : Fin (arity w)) :
    nth (reflectList r w) (Fin.cast (arity_reflect r w).symm i) = r (nth w i.rev) := by
  unfold nth reflectList
  change (w.reverse.map r)[i.val] = r (w[i.rev.val])
  rw [List.getElem_map,List.getElem_reverse]
  congr 1
  congr 1
  simp only [Fin.val_rev,arity_length]
  omega

/-- A literal evaluation respects dependent arity transport. -/
lemma wordEval_of_profile (S : Hierarchy) (w : List Letter) (k : ℕ)
    (l : Fin k → Paper.Field) (f : JointTest k) (h : arity w = k)
    (hl : ∀ i, labels w (Fin.cast h.symm i) = l i)
    (hf : ∀ x, profile w (fun j => x (Fin.cast h j)) = f x) :
    wordEval S w = S k l f := by
  subst k
  have hl' : labels w = l := by funext i; exact hl i
  have hf' : profile w = f := by ext x; exact hf x
  simp only [wordEval,hl',hf']


theorem reflectAppendLength (r : Letter → Letter) (w v : List Letter) :
    arity (reflectList r w ++ v) = arity w + arity v := by simp [reflectList]

theorem nth_reflectAppend_left (r : Letter → Letter) (w v : List Letter) (i : Fin (arity w)) :
    nth (reflectList r w ++ v)
      (Fin.cast (reflectAppendLength r w v).symm (Fin.castAdd (arity v) i)) = r (nth w i.rev) := by
  have he : Fin.cast (reflectAppendLength r w v).symm (Fin.castAdd (arity v) i) =
      Fin.cast (arity_append (reflectList r w) v).symm
        (Fin.castAdd (arity v) (Fin.cast (arity_reflect r w).symm i)) := Fin.ext rfl
  rw [he,nth_append_left,nth_reflect]

theorem nth_reflectAppend_right (r : Letter → Letter) (w v : List Letter) (i : Fin (arity v)) :
    nth (reflectList r w ++ v)
      (Fin.cast (reflectAppendLength r w v).symm (Fin.natAdd (arity w) i)) = nth v i := by
  have he : Fin.cast (reflectAppendLength r w v).symm (Fin.natAdd (arity w) i) =
      Fin.cast (arity_append (reflectList r w) v).symm (Fin.natAdd (arity (reflectList r w)) i) := by
    apply Fin.ext
    simp [reflectList]
  rw [he,nth_append_right]

def reflectedLabels (axis : Fin 4) (w : List Letter) : Fin (arity w) → Paper.Field :=
  fun i => reflectedLabel axis (labels w i.rev)
def reflectedPhase (axis : Fin 4) (w : List Letter) : ℂ :=
  ∏ i : Fin (arity w), reflectPhase axis (labels w i.rev)

/-- Dependent labels match exactly the reversed reflected list followed by the
original positive list, after canonical arity transport. -/
theorem reflectAppend_labels (axis : Fin 4) (u : ℝ) (w v : List Letter)
    (i : Fin (arity w + arity v)) :
    labels (reflectList (reflectLetter axis u) w ++ v)
      (Fin.cast (reflectAppendLength (reflectLetter axis u) w v).symm i) =
      Fin.append (reflectedLabels axis w) (labels v) i := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [labels_nth,nth_reflectAppend_left,reflectedLabels,reflectLetter]
  · simp [labels_nth,nth_reflectAppend_right]

/-- At every configuration the dependent tensor profile is exactly the
physical reflected joint product, including its (complex) spin phases. -/
theorem reflectAppend_profile (axis : Fin 4) (u : ℝ) (w v : List Letter)
    (x : Configuration (arity w + arity v)) :
    profile (reflectList (reflectLetter axis u) w ++ v)
      (fun j => x (Fin.cast (reflectAppendLength (reflectLetter axis u) w v) j)) =
      reflectedPhase axis w * schwartzTensor (reflectedTest axis u (profile w)) (profile v) x := by
  let r := reflectLetter axis u
  let z := reflectList r w ++ v
  let h : arity z = arity w + arity v := reflectAppendLength r w v
  change profile z (fun j => x (Fin.cast h j)) = _
  rw [profile_product]
  have hp : (∏ i : Fin (arity z), (nth z i).test (fun _ => x (Fin.cast h i))) =
      ∏ i : Fin (arity w+arity v), (nth z (Fin.cast h.symm i)).test (fun _ => x i) := by
    exact Fintype.prod_equiv (finCongr h) _ _ (fun i => by simp)
  rw [hp,Fin.prod_univ_add,schwartzTensor_apply,reflectedTest_apply,profile_product,profile_product]
  change (∏ i : Fin (arity w), (nth (reflectList r w++v)
      (Fin.cast (reflectAppendLength r w v).symm (Fin.castAdd (arity v) i))).test
        (fun _ => x (Fin.castAdd (arity v) i))) *
      (∏ i : Fin (arity v), (nth (reflectList r w++v)
      (Fin.cast (reflectAppendLength r w v).symm (Fin.natAdd (arity w) i))).test
        (fun _ => x (Fin.natAdd (arity w) i))) = _
  simp only [nth_reflectAppend_left,nth_reflectAppend_right]
  unfold r reflectLetter
  simp only [smul_apply,smul_eq_mul,reflectedTest_apply,reverseReflect]
  rw [Finset.prod_mul_distrib]
  have hc : (∏ i : Fin (arity w), reflectPhase axis (nth w i.rev).label) = reflectedPhase axis w := by
    simp [reflectedPhase,labels_nth]
  rw [hc]
  have hstar : (∏ i : Fin (arity w), star ((nth w i.rev).test
      (fun _ => reflectPoint axis u (x (Fin.castAdd (arity v) i))))) =
      star (∏ i : Fin (arity w), (nth w i).test
        (fun _ => reflectPoint axis u (x (Fin.castAdd (arity v) i.rev)))) := by
    rw [show star (∏ i : Fin (arity w), (nth w i).test
        (fun _ => reflectPoint axis u (x (Fin.castAdd (arity v) i.rev)))) =
      ∏ i : Fin (arity w), star ((nth w i).test
        (fun _ => reflectPoint axis u (x (Fin.castAdd (arity v) i.rev)))) from by simp only [star_prod]]
    exact Fintype.prod_equiv Fin.revPerm _ _ (fun i => by simp)
  have he : (∏ i : Fin (arity w), star ((nth w i.rev).test
      (reverseReflect axis u (fun _ : Fin 1 => x (Fin.castAdd (arity v) i))))) =
      ∏ i : Fin (arity w), star ((nth w i.rev).test
      (fun _ => reflectPoint axis u (x (Fin.castAdd (arity v) i)))) := by rfl
  rw [he,hstar]
  ring

/-- The complete field-coefficient sum collapses to the explicit monomial
reflection row, not to an arbitrarily chosen reflected field. -/
theorem reflectionCoeff_product (axis : Fin 4) (w : List Letter)
    (m : Fin (arity w) → Paper.Field) :
    reflectionCoeff targetLabelReflection axis (toWord w) m =
      if m = reflectedLabels axis w then reflectedPhase axis w else 0 := by
  classical
  unfold reflectionCoeff reflectedPhase reflectedLabels
  change (∏ i : Fin (arity w), targetReflectionCoeff axis (labels w i.rev) (m i)) = _
  simp_rw [targetReflectionCoeff_row]
  by_cases hm : m = fun i => reflectedLabel axis (labels w i.rev)
  · subst m
    simp
  · have hn : ∃ i, m i ≠ reflectedLabel axis (labels w i.rev) := by
      by_contra! h
      exact hm (funext h)
    obtain ⟨i,hi⟩ := hn
    rw [if_neg hm]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    have hh : m i ≠ reflectedLabel axis (nth w i.rev).label := by simpa only [labels_nth] using hi
    simp [hh]

/-- Close ProductReflectionBinding for every canonical continuous hierarchy:
no physical contact or positivity assumption is needed for this reindexing. -/
theorem productReflectionBinding (S : Hierarchy) (axis : Fin 4) (u : ℝ) :
    ProductReflectionBinding S axis u := by
  classical
  intro w v
  unfold sourceGram
  change ∑ m : Fin (arity w) → Paper.Field,
    reflectionCoeff targetLabelReflection axis (toWord w) m *
      S (arity w+arity v) (Fin.append m (labels v))
        (schwartzTensor (reflectedTest axis u (profile w)) (profile v)) = _
  simp_rw [reflectionCoeff_product]
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  symm
  let r := reflectLetter axis u
  let z := reflectList r w ++ v
  let f := schwartzTensor (reflectedTest axis u (profile w)) (profile v)
  have he := wordEval_of_profile S z (arity w+arity v)
    (Fin.append (reflectedLabels axis w) (labels v)) (reflectedPhase axis w • f)
    (reflectAppendLength r w v) (reflectAppend_labels axis u w v)
    (fun x => by simpa only [smul_apply,smul_eq_mul] using reflectAppend_profile axis u w v x)
  rw [he,map_smul,smul_eq_mul]

#print axioms nth_reflect
#print axioms profile_product
#print axioms reflectAppend_labels
#print axioms reflectAppend_profile
#print axioms reflectionCoeff_product
#print axioms productReflectionBinding

/-- Actual product-profile (9) on the canonical positive-half kernel. No
product-reflection adapter assumption remains. Only the physical exp(D)
source convolution and its three scalar coefficients' properties remain. -/
theorem actualProductHid (S S' : Hierarchy) (axis : Fin 4) (u : ℝ)
    (E : List Letter → ℂ) (w v : Half axis u)
    (hconv : ProductScalarConvolution S S' E)
    (evenE : ∀ z, E z ≠ 0 → Even (oddCount grade z))
    (reflectE : ∀ z, E (reflectList (reflectLetter axis u) z) = star (E z))
    (factorE : ∀ p q : List Letter,
      p.Sublist (reflectList (reflectLetter axis u) w.val) → q.Sublist v.val → E (p++q) = E p * E q) :
    halfGram S' actualJointTensor targetLabelReflection axis u (toHalf w) (toHalf v) =
      pairForm (halfGram S actualJointTensor targetLabelReflection axis u)
        (canonicalCorrection E w) (canonicalCorrection E v) :=
  canonicalProductHid S S' axis u E w v (productReflectionBinding S axis u)
    (productReflectionBinding S' axis u) hconv evenE reflectE factorE

#print axioms actualProductHid
end Step17Prep.Product
