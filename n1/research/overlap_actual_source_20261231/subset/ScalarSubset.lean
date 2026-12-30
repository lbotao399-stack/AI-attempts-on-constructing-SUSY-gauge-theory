import ScalarCorrection

/-! Translations (8)–(9), exact ordered subset deletion. The list enumerates
label POSITIONS, including repeated labels; each branch records the Koszul
shuffle which moves the removed positions first, preserving each order.
The scalar coefficient E is the source coefficient of exp(D); its source
construction/diagonal support is not asserted by this finite consumer. -/
set_option autoImplicit false
noncomputable section
namespace Step17Prep.Subset

variable {L : Type}

def oddCount (grade : L → Bool) (w : List L) : ℕ :=
  (w.filter grade).length

@[simp] theorem oddCount_nil (grade : L → Bool) : oddCount grade [] = 0 := rfl
@[simp] theorem oddCount_cons (grade : L → Bool) (a : L) (w : List L) :
    oddCount grade (a::w) = (if grade a then 1 else 0) + oddCount grade w := by
  cases h : grade a <;> simp [oddCount, h, Nat.add_comm]
@[simp] theorem oddCount_append (grade : L → Bool) (v w : List L) :
    oddCount grade (v++w) = oddCount grade v + oddCount grade w := by
  simp [oddCount]

def cross (m n : ℕ) : ℂ := (-1:ℂ)^(m*n)
@[simp] theorem cross_zero_left (n : ℕ) : cross 0 n = 1 := by simp [cross]
@[simp] theorem cross_zero_right (n : ℕ) : cross n 0 = 1 := by simp [cross]
theorem cross_add_left (a b c : ℕ) : cross (a+b) c = cross a c * cross b c := by
  rw [cross,cross,cross,Nat.add_mul,pow_add]
theorem cross_add_right (a b c : ℕ) : cross a (b+c) = cross a b * cross a c := by
  rw [cross,cross,cross,Nat.mul_add,pow_add]
theorem cross_symm (m n : ℕ) : cross m n = cross n m := by rw [cross,cross,Nat.mul_comm]
@[simp] theorem cross_square (m n : ℕ) : cross m n * cross m n = 1 := by
  unfold cross
  rw [← mul_pow]
  norm_num
@[simp] theorem star_cross (m n : ℕ) : star (cross m n) = cross m n := by simp [cross]
theorem cross_even_right (m n : ℕ) (h : Even n) : cross m n = 1 := by
  obtain ⟨k,rfl⟩ := h
  rw [cross_add_right,cross_square]
theorem cross_even_left (m n : ℕ) (h : Even m) : cross m n = 1 := by
  rw [cross_symm]
  exact cross_even_right _ _ h

/-- The labels of each part retain their order. Even equal list values can
arise from different position choices and are deliberately counted repeatedly. -/
structure Split (L : Type) where
  removed : List L
  kept : List L
  sign : ℂ

def removeHead (a : L) (p : Split L) : Split L := ⟨a::p.removed,p.kept,p.sign⟩
def keepHead (grade : L → Bool) (a : L) (p : Split L) : Split L :=
  ⟨p.removed,a::p.kept,cross (if grade a then 1 else 0) (oddCount grade p.removed) * p.sign⟩

def splits (grade : L → Bool) : List L → List (Split L)
  | [] => [⟨[],[],1⟩]
  | a::w => (splits grade w).map (removeHead a) ++ (splits grade w).map (keepHead grade a)

/-- Joining two ordered subsets has exactly one extra crossing: kept odd
letters of the left block against removed odd letters of the right block. -/
def join (grade : L → Bool) (p q : Split L) : Split L :=
  ⟨p.removed ++ q.removed, p.kept ++ q.kept,
    p.sign*q.sign*cross (oddCount grade p.kept) (oddCount grade q.removed)⟩

theorem remove_join (grade : L → Bool) (a : L) (p q : Split L) :
    removeHead a (join grade p q) = join grade (removeHead a p) q := rfl

theorem keep_join (grade : L → Bool) (a : L) (p q : Split L) :
    keepHead grade a (join grade p q) = join grade (keepHead grade a p) q := by
  cases p; cases q
  simp [keepHead, join, cross_add_right, cross_add_left]
  ring

/-- Exact enumeration of positional masks across consecutive disjoint blocks. -/
theorem splits_append (grade : L → Bool) (u v : List L) :
    splits grade (u++v) = (splits grade u).flatMap (fun p =>
      (splits grade v).map (join grade p)) := by
  induction u with
  | nil =>
    simp only [List.nil_append,splits,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    have he : join grade (⟨[],[],1⟩ : Split L) = id := by
      funext p; cases p; simp [join]
    simp only [he,List.map_id]
  | cons a u ih =>
    simp only [List.cons_append, splits, ih, List.map_flatMap,
      List.flatMap_append, List.flatMap_map, List.map_map, Function.comp_def,
      remove_join, keep_join]

/-- Odd-count conservation for every positional split. -/
theorem split_grade (grade : L → Bool) (w : List L) (p : Split L)
    (hp : p ∈ splits grade w) : oddCount grade p.removed + oddCount grade p.kept = oddCount grade w := by
  induction w generalizing p with
  | nil =>
    simp [splits] at hp
    subst p
    rfl
  | cons a w ih =>
    simp only [splits,List.mem_append,List.mem_map] at hp
    rcases hp with ⟨q,hq,rfl⟩|⟨q,hq,rfl⟩ <;>
      have he := ih q hq <;>
      simp only [removeHead,keepHead,oddCount_cons] <;> omega

/-- Both surviving and deleted lists are order-preserving sublists. -/
theorem split_sublists (grade : L → Bool) (w : List L) (p : Split L)
    (hp : p ∈ splits grade w) : p.removed.Sublist w ∧ p.kept.Sublist w := by
  induction w generalizing p with
  | nil => simp [splits] at hp; subst p; simp
  | cons a w ih =>
    simp only [splits,List.mem_append,List.mem_map] at hp
    rcases hp with ⟨q,hq,rfl⟩|⟨q,hq,rfl⟩
    · exact ⟨(ih q hq).1.cons_cons a, (ih q hq).2.cons a⟩
    · exact ⟨(ih q hq).1.cons a, (ih q hq).2.cons_cons a⟩

/-- (8) evaluated against an arbitrary receiver of the original words. -/
def correctedValue (grade : L → Bool) (E ω : List L → ℂ) (w : List L) : ℂ :=
  ((splits grade w).map (fun p => p.sign * E p.removed * ω p.kept)).sum

/-- (8) as an actual finite formal linear combination; repeated retained
subwords are summed by Finsupp rather than incorrectly counted once. -/
def correction (grade : L → Bool) (E : List L → ℂ) (w : List L) : List L →₀ ℂ :=
  ((splits grade w).map (fun p => Finsupp.single p.kept (p.sign * E p.removed))).sum

@[simp] theorem correction_empty (grade : L → Bool) (E : List L → ℂ) (hE : E [] = 1) :
    correction grade E [] = Finsupp.single [] 1 := by simp [correction,splits,hE]

lemma finsupp_list_sum_eval (ω : List L → ℂ) (l : List (List L × ℂ)) :
    (((l.map (fun p => Finsupp.single p.1 p.2)).sum).sum fun u c => c*ω u) =
    (l.map (fun p => p.2*ω p.1)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [Finsupp.sum_add_index' (h := fun u c => c*ω u) (fun _ => zero_mul _)
      (fun _ _ _ => add_mul _ _ _), Finsupp.sum_single_index (zero_mul _), ih]

theorem correction_eval (grade : L → Bool) (E ω : List L → ℂ) (w : List L) :
    (correction grade E w).sum (fun u c => c*ω u) = correctedValue grade E ω w := by
  have h := finsupp_list_sum_eval ω ((splits grade w).map (fun p => (p.kept,p.sign*E p.removed)))
  simpa only [correction,correctedValue,List.map_map,Function.comp_def] using h


lemma sum_flatMap_map {A B : Type} (l : List A) (f : A → List B) (g : B → ℂ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

/-- Even scalar coefficients factor on the appropriate separated halves.
The factor assumption is restricted to positional subwords of that pair;
it is not imposed on arbitrary overlapping profiles. -/
theorem corrected_append (grade : L → Bool) (E ω : List L → ℂ) (u v : List L)
    (evenE : ∀ w, E w ≠ 0 → Even (oddCount grade w))
    (factorE : ∀ p q : List L, p.Sublist u → q.Sublist v → E (p++q) = E p * E q) :
    correctedValue grade E ω (u++v) =
      ((splits grade u).map (fun p => ((splits grade v).map (fun q =>
        (p.sign*E p.removed) * (q.sign*E q.removed) * ω (p.kept++q.kept))).sum)).sum := by
  unfold correctedValue
  rw [splits_append, sum_flatMap_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro q hq
  simp only [Function.comp_def,join]
  rw [factorE _ _ (split_sublists grade u p hp).1 (split_sublists grade v q hq).1]
  by_cases he : E q.removed = 0
  · simp [he]
  · rw [cross_even_right _ _ (evenE _ he)]
    ring

/-- A reflected word reverses its actual order and reflects each letter. Its
letter function is grade preserving; the coefficients of complex conjugation
are carried by the scalar identity below, not silently dropped. -/
def reflectList (r : L → L) (w : List L) : List L := w.reverse.map r

@[simp] theorem reflectList_nil (r : L → L) : reflectList r [] = [] := rfl
@[simp] theorem reflectList_cons (r : L → L) (a : L) (w : List L) :
    reflectList r (a::w) = reflectList r w ++ [r a] := by simp [reflectList]

@[simp] theorem oddCount_reflect (grade : L → Bool) (r : L → L)
    (hr : ∀ a, grade (r a) = grade a) (w : List L) :
    oddCount grade (reflectList r w) = oddCount grade w := by
  have he : grade ∘ r = grade := funext hr
  simp [oddCount,reflectList,List.filter_map,he,List.filter_reverse]

/-- On reversal every removed/kept odd pair reverses its relative order.
Thus the sign changes by exactly cross(odd removed, odd kept). -/
def reflectSplit (grade : L → Bool) (r : L → L) (p : Split L) : Split L :=
  ⟨reflectList r p.removed, reflectList r p.kept,
    p.sign * cross (oddCount grade p.removed) (oddCount grade p.kept)⟩

def emptySplit : Split L := ⟨[],[],1⟩

lemma reflect_remove_join (grade : L → Bool) (r : L → L) (hr : ∀ a, grade (r a) = grade a)
    (a : L) (p : Split L) :
    reflectSplit grade r (removeHead a p) =
      join grade (reflectSplit grade r p) (removeHead (r a) emptySplit) := by
  cases p
  simp [reflectSplit,removeHead,join,emptySplit,oddCount_reflect grade r hr,cross_add_left,hr,
    cross_symm (if grade a then 1 else 0)]
  ring

lemma reflect_keep_join (grade : L → Bool) (r : L → L) (hr : ∀ a, grade (r a) = grade a)
    (a : L) (p : Split L) :
    reflectSplit grade r (keepHead grade a p) =
      join grade (reflectSplit grade r p) (keepHead grade (r a) emptySplit) := by
  cases p
  simp [reflectSplit,keepHead,join,emptySplit,oddCount_reflect grade r hr,cross_add_right,hr]
  rw [cross_symm _ (if grade a then 1 else 0)]
  ring_nf
  simp [pow_two,cross_square]

/-- Splitting the reflected ordered list counts each same mask exactly once.
The deterministic mask enumeration order itself may reverse, so Perm (not
set equality) is the correct multiplicity-safe relation. -/
lemma flatMap_two_perm {A B : Type} (xs : List A) (f g : A → B) :
    (xs.flatMap fun x => [f x,g x]).Perm (xs.map f ++ xs.map g) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons]
    exact (ih.cons (g a) |>.cons (f a)).trans (List.perm_middle.symm.cons (f a))

theorem splits_reflect (grade : L → Bool) (r : L → L) (hr : ∀ a, grade (r a) = grade a)
    (u : List L) : (splits grade (reflectList r u)).Perm
      ((splits grade u).map (reflectSplit grade r)) := by
  induction u with
  | nil => simp [splits,reflectSplit]
  | cons a u ih =>
    rw [reflectList_cons,splits_append]
    refine ((ih.flatMap_right fun p => (splits grade [r a]).map (join grade p))).trans ?_
    simp only [List.flatMap_map,splits,List.map_cons,List.map_nil,List.cons_append,
      List.nil_append,List.map_append,List.map_map,Function.comp_def]
    convert flatMap_two_perm (splits grade u)
      (fun p => reflectSplit grade r (removeHead a p))
      (fun p => reflectSplit grade r (keepHead grade a p)) using 1
    apply List.flatMap_congr
    intro p hp
    rw [reflect_remove_join grade r hr,reflect_keep_join grade r hr]
    rfl


lemma split_sign_real (grade : L → Bool) (w : List L) (p : Split L)
    (hp : p ∈ splits grade w) : star p.sign = p.sign := by
  induction w generalizing p with
  | nil => simp [splits] at hp; subst p; simp
  | cons a w ih =>
    simp only [splits,List.mem_append,List.mem_map] at hp
    rcases hp with ⟨q,hq,rfl⟩|⟨q,hq,rfl⟩
    · exact ih q hq
    · simp [keepHead,ih q hq]

/-- Even scalar reflection cancels exactly the reversal shuffle. No extra
phase is inserted on odd external words: the removed scalar is even. -/
theorem reflected_split_coefficient (grade : L → Bool) (r : L → L)
    (E : List L → ℂ) (w : List L) (p : Split L) (hp : p ∈ splits grade w)
    (evenE : ∀ v, E v ≠ 0 → Even (oddCount grade v))
    (reflectE : ∀ v, E (reflectList r v) = star (E v)) :
    (reflectSplit grade r p).sign * E (reflectSplit grade r p).removed =
      star (p.sign * E p.removed) := by
  simp only [reflectSplit,reflectE,star_mul,split_sign_real grade w p hp]
  by_cases he : E p.removed = 0
  · simp [he]
  · rw [cross_even_left _ _ (evenE _ he),mul_one,mul_comm]

lemma correction_eval_star (grade : L → Bool) (E ω : List L → ℂ) (w : List L) :
    (correction grade E w).sum (fun u c => star c*ω u) =
      ((splits grade w).map (fun p => star (p.sign*E p.removed)*ω p.kept)).sum := by
  unfold correction
  generalize splits grade w = l
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [Finsupp.sum_add_index' (h := fun u c => star c*ω u)
      (fun _ => by simp) (fun _ _ _ => by rw [star_add,add_mul]),
      Finsupp.sum_single_index (by simp), ih]

/-- The source Gram for an ordered product-profile word, before Hilbert-space
completion. `ω` receives the original reflected-left/positive-right order. -/
def wordKernel (r : L → L) (ω : List L → ℂ) (u v : List L) : ℂ :=
  ω (reflectList r u ++ v)

/-- (9) for an actual signed subset convolution. The disjoint support input
is precisely factorE on subwords of the reflected and unreflected lists.
This proves the corrected Gram as a double conjugated finite sum, rather
than assuming that identity (or assuming positivity of the subtraction). -/
theorem corrected_reflected_pair (grade : L → Bool) (r : L → L) (hr : ∀ a, grade (r a) = grade a)
    (E ω : List L → ℂ) (u v : List L)
    (evenE : ∀ w, E w ≠ 0 → Even (oddCount grade w))
    (reflectE : ∀ w, E (reflectList r w) = star (E w))
    (factorE : ∀ p q : List L, p.Sublist (reflectList r u) → q.Sublist v → E (p++q) = E p * E q) :
    correctedValue grade E ω (reflectList r u ++ v) =
      Step18Prep.correctedKernel (wordKernel r ω) (correction grade E) u v := by
  rw [corrected_append grade E ω _ _ evenE factorE]
  let Ψ (p : Split L) := ((splits grade v).map (fun q =>
    (p.sign*E p.removed) * (q.sign*E q.removed) * ω (p.kept++q.kept))).sum
  change ((splits grade (reflectList r u)).map Ψ).sum = _
  rw [((splits_reflect grade r hr u).map Ψ).sum_eq,List.map_map]
  unfold Step18Prep.correctedKernel
  -- Expand the right-hand Finsupp sums by algebraic multilinearity.
  have he : (fun x c => (correction grade E v).sum (fun y d => star c * wordKernel r ω x y * d)) =
      (fun x c => star c * ((correction grade E v).sum fun y d => d * wordKernel r ω x y)) := by
    funext x c
    rw [Finsupp.mul_sum]
    apply Finsupp.sum_congr
    intro y hy
    ring
  rw [he,correction_eval_star]
  unfold correctedValue wordKernel at *
  -- The reflection factor is precisely the conjugated coefficient on each left split.
  congr 1
  apply List.map_congr_left
  intro p hp
  change Ψ (reflectSplit grade r p) = _
  unfold Ψ
  rw [reflected_split_coefficient grade r E u p hp evenE reflectE]
  rw [correction_eval]
  unfold correctedValue
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro q hq
  simp only [reflectSplit]
  ring

#print axioms splits_append
#print axioms split_grade
#print axioms split_sublists
#print axioms correction_empty
#print axioms correction_eval
#print axioms corrected_append
#print axioms splits_reflect
#print axioms reflected_split_coefficient
#print axioms corrected_reflected_pair
end Step17Prep.Subset
