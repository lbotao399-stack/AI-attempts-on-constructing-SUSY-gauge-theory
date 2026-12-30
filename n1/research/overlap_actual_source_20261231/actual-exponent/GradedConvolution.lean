import ScalarExponentFactor

/-! Ordered nilpotent source coefficient convolution, with exactly the
positional Koszul shuffle of Translations (2),(5),(8). We use the previously
proved mask recursion, not a power set of label values. Associativity follows
by removing the first letter and its explicit crossing twist; no abstract
commutative source ring is assumed. -/
set_option autoImplicit false
noncomputable section
namespace Step17Prep.Exponent
open Step17Prep.Subset

variable {L : Type}
abbrev Coeff (L : Type) := List L → ℂ

def conv (grade : L → Bool) (F G : Coeff L) : Coeff L := correctedValue grade F G

def oneCoeff : Coeff L := fun w => if w = [] then 1 else 0

def head (a : L) (F : Coeff L) : Coeff L := fun w => F (a::w)

def twist (grade : L → Bool) (a : L) (F : Coeff L) : Coeff L :=
  fun w => cross (if grade a then 1 else 0) (oddCount grade w) * F w

/-- The head's position is removed or retained. Retaining it crosses exactly
all removed odd positions in the tail. -/
theorem conv_cons (grade : L → Bool) (F G : Coeff L) (a : L) (w : List L) :
    conv grade F G (a::w) = conv grade (head a F) G w + conv grade (twist grade a F) (head a G) w := by
  unfold conv correctedValue
  simp only [splits,List.map_append,List.sum_append,List.map_map,Function.comp_def]
  congr 1
  congr 1
  apply List.map_congr_left
  intro p hp
  simp only [keepHead,head,twist]
  ring

theorem conv_add_left (grade : L → Bool) (F G H : Coeff L) :
    conv grade (F+G) H = conv grade F H + conv grade G H := by
  funext w
  unfold conv correctedValue
  simp only [Pi.add_apply,mul_add,add_mul,List.sum_map_add]

theorem conv_add_right (grade : L → Bool) (F G H : Coeff L) :
    conv grade F (G+H) = conv grade F G + conv grade F H := by
  funext w
  unfold conv correctedValue
  simp only [Pi.add_apply,mul_add,List.sum_map_add]

theorem conv_smul_left (grade : L → Bool) (c : ℂ) (F G : Coeff L) :
    conv grade (c • F) G = c • conv grade F G := by
  funext w
  unfold conv correctedValue
  simp only [Pi.smul_apply,smul_eq_mul,← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro p hp
  ring

theorem conv_smul_right (grade : L → Bool) (c : ℂ) (F G : Coeff L) :
    conv grade F (c • G) = c • conv grade F G := by
  funext w
  unfold conv correctedValue
  simp only [Pi.smul_apply,smul_eq_mul,← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro p hp
  ring

/-- The crossing character is multiplicative because split grade is conserved. -/
theorem twist_conv (grade : L → Bool) (a : L) (F G : Coeff L) :
    twist grade a (conv grade F G) = conv grade (twist grade a F) (twist grade a G) := by
  funext w
  unfold twist conv correctedValue
  rw [← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro p hp
  rw [← split_grade grade w p hp,cross_add_right]
  ring

theorem head_conv (grade : L → Bool) (a : L) (F G : Coeff L) :
    head a (conv grade F G) = conv grade (head a F) G + conv grade (twist grade a F) (head a G) := by
  funext w
  exact conv_cons grade F G a w

/-- Associativity of the exact signed positional convolution. The induction
expands all three possible destinations of a head and uses the twist law. -/
theorem conv_assoc_at (grade : L → Bool) (F G H : Coeff L) (w : List L) :
    conv grade (conv grade F G) H w = conv grade F (conv grade G H) w := by
  induction w generalizing F G H with
  | nil => simp [conv,correctedValue,splits,mul_assoc]
  | cons a w ih =>
    rw [conv_cons,conv_cons,head_conv,twist_conv,head_conv,
      conv_add_left,conv_add_right]
    simp only [Pi.add_apply]
    rw [ih (head a F) G H, ih (twist grade a F) (head a G) H,
      ih (twist grade a F) (twist grade a G) (head a H)]
    rw [← add_assoc]

theorem conv_assoc (grade : L → Bool) (F G H : Coeff L) :
    conv grade (conv grade F G) H = conv grade F (conv grade G H) :=
  funext (conv_assoc_at grade F G H)

/-- Complement swaps the two order-preserving lists and changes the shuffle
sign by the crossing of all odd removed/kept pairs. -/
def swapSplit (grade : L → Bool) (p : Split L) : Split L :=
  ⟨p.kept,p.removed,p.sign*cross (oddCount grade p.removed) (oddCount grade p.kept)⟩

lemma swap_remove (grade : L → Bool) (a : L) (p : Split L) :
    swapSplit grade (removeHead a p) = keepHead grade a (swapSplit grade p) := by
  cases p
  simp [swapSplit,removeHead,keepHead,cross_add_left]
  ring

lemma swap_keep (grade : L → Bool) (a : L) (p : Split L) :
    swapSplit grade (keepHead grade a p) = removeHead a (swapSplit grade p) := by
  cases p
  simp [swapSplit,removeHead,keepHead,cross_add_right]
  rw [cross_symm _ (if grade a then 1 else 0)]
  ring_nf
  simp [pow_two,cross_square]

theorem splits_swap (grade : L → Bool) (w : List L) :
    (splits grade w).Perm ((splits grade w).map (swapSplit grade)) := by
  induction w with
  | nil => simp [splits,swapSplit]
  | cons a w ih =>
    simp only [splits,List.map_append,List.map_map,Function.comp_def,swap_remove,swap_keep]
    have hr := ih.map (removeHead a)
    have hk := ih.map (keepHead grade a)
    have he := (hr.append hk).trans List.perm_append_comm
    simpa only [List.map_map,Function.comp_def] using he

def EvenCoeff (grade : L → Bool) (F : Coeff L) : Prop :=
  ∀ w, F w ≠ 0 → Even (oddCount grade w)

/-- An even coefficient commutes with any coefficient under the actual signed
convolution; no false commutativity on two arbitrary odd sources. -/
theorem conv_comm_even (grade : L → Bool) (F G : Coeff L) (hF : EvenCoeff grade F) :
    conv grade F G = conv grade G F := by
  funext w
  unfold conv correctedValue
  rw [((splits_swap grade w).map (fun p => p.sign*F p.removed*G p.kept)).sum_eq]
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  simp only [Function.comp_def,swapSplit]
  by_cases he : F p.kept = 0
  · simp [he]
  · rw [cross_even_right _ _ (hF _ he),mul_one]
    ring

/-- The empty coefficient is the exact unit, with no repeated-label division. -/
theorem conv_one_left (grade : L → Bool) (F : Coeff L) : conv grade oneCoeff F = F := by
  funext w
  unfold conv correctedValue oneCoeff
  have h : ((splits grade w).map (fun p => p.sign*(if p.removed=[] then 1 else 0)*F p.kept)) =
      ((splits grade w).map (fun p => if p.removed=[] then p.sign*F p.kept else 0)) := by
    apply List.map_congr_left
    intro p hp
    split <;> simp_all
  rw [h,sum_emptyRemoved]
  simp

theorem one_even (grade : L → Bool) : EvenCoeff grade (oneCoeff : Coeff L) := by
  intro w h
  by_cases he : w = []
  · subst w; simp
  · simp [oneCoeff,he] at h

theorem conv_one_right (grade : L → Bool) (F : Coeff L) : conv grade F oneCoeff = F := by
  rw [← conv_comm_even grade oneCoeff F (one_even grade),conv_one_left]

/-- The head derivative is ordinary Leibniz if its LEFT factor is even. -/
theorem twist_even (grade : L → Bool) (a : L) (F : Coeff L) (hF : EvenCoeff grade F) :
    twist grade a F = F := by
  funext w
  unfold twist
  by_cases h : F w = 0
  · simp [h]
  · rw [cross_even_right _ _ (hF _ h),one_mul]
theorem head_conv_even (grade : L → Bool) (a : L) (F G : Coeff L) (hF : EvenCoeff grade F) :
    head a (conv grade F G) = conv grade (head a F) G + conv grade F (head a G) := by
  rw [head_conv,twist_even grade a F hF]

#print axioms conv_cons
#print axioms twist_conv
#print axioms conv_assoc
#print axioms splits_swap
#print axioms conv_comm_even
#print axioms conv_one_left
#print axioms conv_one_right
#print axioms head_conv_even
end Step17Prep.Exponent
