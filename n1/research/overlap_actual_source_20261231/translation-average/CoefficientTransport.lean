import PhysicalScalarLawsLimit

/-! Naturality of the *actual positional graded coefficient algebra* under a
common grade-preserving profile map. Every positional mask, including repeated
labels, is transported with the identical Koszul sign. This proves the
translation covariance of literal powers and actualExp, without assuming
an abstract polynomial-action homomorphism or an exponent covariance axiom. -/
set_option autoImplicit false
noncomputable section
open Step17Prep.Subset Step17Prep.Exponent
open scoped BigOperators
namespace Step17Prep.TranslationAverage
variable {L : Type}

def pullback (t : L → L) (F : Coeff L) : Coeff L := fun w => F (w.map t)

/-- A common profile map preserves the number of odd positional letters. -/
theorem oddCount_map (grade : L → Bool) (t : L → L) (ht : ∀ a,grade (t a)=grade a) (w : List L) :
    oddCount grade (w.map t) = oddCount grade w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [oddCount_cons,ht,ih]

/-- Keep exactly the same split positions and their scalar sign. -/
def mapSplit (t : L → L) (p : Split L) : Split L := ⟨p.removed.map t,p.kept.map t,p.sign⟩

@[simp] theorem mapSplit_remove (t : L → L) (a : L) (p : Split L) :
    mapSplit t (removeHead a p) = removeHead (t a) (mapSplit t p) := rfl

theorem mapSplit_keep (grade : L → Bool) (t : L → L) (ht : ∀ a,grade (t a)=grade a)
    (a : L) (p : Split L) :
    mapSplit t (keepHead grade a p) = keepHead grade (t a) (mapSplit t p) := by
  cases p
  simp [mapSplit,keepHead,ht,oddCount_map grade t ht]

/-- Exact map of the full list of positional masks, not a set of subwords. -/
theorem splits_map (grade : L → Bool) (t : L → L) (ht : ∀ a,grade (t a)=grade a)
    (w : List L) : splits grade (w.map t) = (splits grade w).map (mapSplit t) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [List.map_cons,splits,ih,List.map_append,List.map_map,Function.comp_def,
      mapSplit_remove,mapSplit_keep grade t ht]

/-- The explicit convolution commutes with simultaneous profile translation
without requiring any invariance of individual physical source coefficients. -/
theorem pullback_conv (grade : L → Bool) (t : L → L) (ht : ∀ a,grade (t a)=grade a)
    (F G : Coeff L) : pullback t (conv grade F G) = conv grade (pullback t F) (pullback t G) := by
  funext w
  unfold pullback conv correctedValue
  rw [splits_map grade t ht,List.map_map]
  rfl

@[simp] theorem pullback_one (t : L → L) : pullback t (oneCoeff : Coeff L) = oneCoeff := by
  funext w
  cases w <;> simp [pullback,oneCoeff]

@[simp] theorem pullback_neg (t : L → L) (F : Coeff L) : pullback t (-F) = -pullback t F := rfl

theorem pullback_power (grade : L → Bool) (t : L → L) (ht : ∀ a,grade (t a)=grade a)
    (F : Coeff L) (n : ℕ) : pullback t (power grade F n) = power grade (pullback t F) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [power_succ,pullback_conv grade t ht,ih,power_succ]

/-- Naturality of the exact factorial exponential, with the true word length
unchanged by the profile map. Neither F even nor F([])=0 is needed for this
finite naturality equality. -/
theorem pullback_actualExp (grade : L → Bool) (t : L → L) (ht : ∀ a,grade (t a)=grade a)
    (F : Coeff L) : pullback t (actualExp grade F) = actualExp grade (pullback t F) := by
  funext w
  unfold pullback actualExp
  rw [List.length_map,truncExp_apply,truncExp_apply]
  apply Finset.sum_congr rfl
  intro n hn
  have h := congrFun (pullback_power grade t ht F n) w
  exact congrArg (fun z : ℂ => (n.factorial:ℂ)⁻¹*z) h

#print axioms oddCount_map
#print axioms splits_map
#print axioms pullback_conv
#print axioms pullback_power
#print axioms pullback_actualExp
end Step17Prep.TranslationAverage
