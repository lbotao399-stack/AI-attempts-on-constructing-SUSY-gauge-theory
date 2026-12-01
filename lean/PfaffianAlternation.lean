import WardPfaffianContact

namespace PfaffianAlternation

variable {V : Type} (b : V → V → Int)

def removeSigned (x : V) (f : List V → Int) : (l : List V) → Int
  | [] => 0
  | y :: l => b x y * f l - removeSigned x (fun w => f (y :: w)) l

theorem remove_sub (x : V) (f g : List V → Int) (l : List V) :
    removeSigned b x (fun w => f w - g w) l =
      removeSigned b x f l - removeSigned b x g l := by
  induction l generalizing f g with
  | nil => simp [removeSigned]
  | cons z l ih =>
    simp only [removeSigned, ih, Int.mul_sub]
    omega

theorem remove_scale (x : V) (c : Int) (f : List V → Int) (l : List V) :
    removeSigned b x (fun w => c * f w) l = c * removeSigned b x f l := by
  induction l generalizing f with
  | nil => simp [removeSigned]
  | cons z l ih =>
    simp only [removeSigned, ih, Int.mul_sub]
    congr 1
    ac_rfl

theorem remove_zero (x : V) (l : List V) :
    removeSigned b x (fun _ => 0) l = 0 := by
  induction l with
  | nil => rfl
  | cons z l ih => simp [removeSigned, ih]

theorem remove_neg (x : V) (f : List V → Int) (l : List V) :
    removeSigned b x (fun w => - f w) l = - removeSigned b x f l := by
  simpa only [Int.zero_sub, remove_zero] using
    remove_sub b x (fun _ => 0) f l

theorem remove_anticomm (x y : V) (f : List V → Int) (l : List V) :
    removeSigned b x (removeSigned b y f) l =
      - removeSigned b y (removeSigned b x f) l := by
  induction l generalizing f with
  | nil => simp [removeSigned]
  | cons z l ih =>
    simp only [removeSigned, remove_sub, remove_scale]
    rw [ih (fun w => f (z :: w))]
    ac_nf
    omega

def Alternates (f : List V → Int) : Prop :=
  ∀ (p : List V) x y r, f (p ++ x :: y :: r) = - f (p ++ y :: x :: r)

theorem remove_alternates (x : V) (f : List V → Int) (hf : Alternates f) :
    Alternates (removeSigned b x f) := by
  intro p
  induction p generalizing f with
  | nil =>
    intro y z r
    simp only [List.nil_append, removeSigned]
    have eq : (fun w => f (y :: z :: w)) = (fun w => - f (z :: y :: w)) :=
      funext (hf [] y z)
    rw [eq, remove_neg]
    omega
  | cons z p ih =>
    intro y w r
    have hz : Alternates (fun l => f (z :: l)) :=
      fun p' x' y' r' => hf (z :: p') x' y' r'
    simp only [List.cons_append, removeSigned, hf p y w r, Int.mul_neg,
      ih (fun l => f (z :: l)) hz y w r]
    omega


def pfList : Nat → List V → Int
  | _, [] => 1
  | 0, _ :: _ => 0
  | n+1, x :: l => removeSigned b x (pfList n) l

theorem pf_alternates (skew : ∀ x y, b x y = -b y x) (n : Nat) :
    Alternates (pfList b n) := by
  induction n with
  | zero =>
    intro p x y r
    cases p <;> rfl
  | succ n ih =>
    intro p x y r
    cases p with
    | nil =>
      cases n with
      | zero =>
        simp [pfList, removeSigned, remove_zero, skew x y, Int.neg_mul]
      | succ n =>
        simp only [List.nil_append, pfList, removeSigned]
        change b x y * pfList b (n+1) r - removeSigned b x (removeSigned b y (pfList b n)) r = -(b y x * pfList b (n+1) r - removeSigned b y (removeSigned b x (pfList b n)) r)
        rw [remove_anticomm b x y (pfList b n) r, skew x y, Int.neg_mul]
        omega
    | cons z p =>
      exact remove_alternates b z (pfList b n) ih p x y r

theorem eval_duplicate (f : List V → Int) (hf : Alternates f)
    (left right : List V) (x : V) (h : x ∈ left) :
    f (left ++ x :: right) = 0 := by
  have meet (p l : List V) : f (p ++ x :: (l ++ x :: right)) = 0 := by
    induction l generalizing p with
    | nil =>
      have hs := hf p x x right
      simp only [List.nil_append]
      omega
    | cons z l sub =>
      have hs := hf p x z (l ++ x :: right)
      have hz := sub (p ++ [z])
      simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hz
      simp only [List.cons_append]
      rw [hs, hz]
      rfl
  have gen (p l : List V) (hm : x ∈ l) : f (p ++ l ++ x :: right) = 0 := by
    induction l generalizing p with
    | nil => simp at hm
    | cons y l ih =>
      rcases List.mem_cons.mp hm with eq | hm
      · subst y
        simpa [List.append_assoc] using meet p l
      · have hz := ih (p ++ [y]) hm
        simpa [List.append_assoc] using hz
  simpa using gen [] left h

section Additivity
variable [Add V]
variable (leftAdd : ∀ x y z, b (x+y) z = b x z + b y z)
include leftAdd

theorem remove_add_slot (x y : V) (f : List V → Int) (l : List V) :
    removeSigned b (x+y) f l = removeSigned b x f l + removeSigned b y f l := by
  induction l generalizing f with
  | nil => rfl
  | cons z l ih =>
    simp only [removeSigned, leftAdd, ih, Int.add_mul]
    omega

end Additivity

theorem eval_add_slot [Add V] (f : List V → Int) (hf : Alternates f)
    (atHead : ∀ x y r, f ((x+y)::r) = f (x::r) + f (y::r))
    (p r : List V) (x y : V) :
    f (p ++ (x+y)::r) = f (p ++ x::r) + f (p ++ y::r) := by
  have gen (q r : List V) :
      f (q.reverse ++ (x+y)::r) = f (q.reverse ++ x::r) + f (q.reverse ++ y::r) := by
    induction q generalizing r with
    | nil => exact atHead x y r
    | cons z q ih =>
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      rw [hf q.reverse z (x+y) r, hf q.reverse z x r, hf q.reverse z y r, ih (z::r)]
      omega
  simpa using gen p.reverse r

theorem pf_add_slot [Add V] (skew : ∀ x y, b x y = -b y x)
    (leftAdd : ∀ x y z, b (x+y) z = b x z + b y z)
    (n : Nat) (p r : List V) (x y : V) :
    pfList b n (p ++ (x+y)::r) = pfList b n (p ++ x::r) + pfList b n (p ++ y::r) := by
  apply eval_add_slot (pfList b n) (pf_alternates b skew n) _ p r x y
  intro a c l
  cases n with
  | zero => rfl
  | succ n => exact remove_add_slot b leftAdd a c (pfList b n) l


theorem remove_by_index (x : V) (f : List V → Int) (l : List V) (offset : Nat) :
    ((l.zipIdx offset).map fun (y,k) =>
      ((-1 : Int)^k) * b x y * f (l.eraseIdx (k-offset))).sum =
     ((-1 : Int)^offset) * removeSigned b x f l := by
  induction l generalizing f offset with
  | nil => simp [removeSigned]
  | cons z l ih =>
    simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, Nat.sub_self,
      List.eraseIdx_cons_zero, removeSigned]
    have ht := ih (fun w => f (z :: w)) (offset+1)
    have hmap :
        ((l.zipIdx (offset+1)).map fun (y,k) =>
            (-1 : Int)^k * b x y * f ((z::l).eraseIdx (k-offset))) =
        ((l.zipIdx (offset+1)).map fun (y,k) =>
            (-1 : Int)^k * b x y * f (z :: l.eraseIdx (k-(offset+1)))) := by
      apply List.map_congr_left
      intro pair hp
      obtain ⟨y,k⟩ := pair
      have hk : offset+1 ≤ k := by
        exact (List.mem_zipIdx hp).1
      have he : k-offset = k-(offset+1)+1 := by omega
      simp only [he, List.eraseIdx_cons_succ]
    rw [hmap, ht, Int.mul_sub, Int.pow_succ]
    simp only [Int.mul_neg_one, Int.neg_mul, Int.mul_assoc]
    omega


/-- The signed-removal definition agrees with the original pruned evaluator. -/
theorem matches_pruned (n : Nat) (l : List V) :
    WardPfaffianContact.pf b n l = pfList b n l := by
  induction n generalizing l with
  | zero => cases l <;> rfl
  | succ n ih =>
    cases l with
    | nil => rfl
    | cons x l =>
      rw [WardPfaffianContact.ordered_expansion, pfList]
      simpa only [ih, Nat.sub_zero, Int.pow_zero, Int.one_mul] using
        remove_by_index b x (pfList b n) l 0

theorem pruned_swap (skew : ∀ x y, b x y = -b y x)
    (n : Nat) : Alternates (WardPfaffianContact.pf b n) := by
  intro p x y r
  simpa only [matches_pruned] using pf_alternates b skew n p x y r

/-- Adding a combination of earlier vectors to one slot leaves the integer
    Pfaffian unchanged, without a rank or invertibility hypothesis. -/
theorem pruned_shear [Add V] [Zero V]
    (skew : ∀ x y, b x y = -b y x)
    (leftAdd : ∀ x y z, b (x+y) z = b x z + b y z)
    (zeroRight : ∀ x : V, x + 0 = x)
    (n : Nat) (left right : List V) (v : V) (added : List V)
    (h : ∀ x ∈ added, x ∈ left) :
    WardPfaffianContact.pf b n (left ++ (v + added.foldr (· + ·) 0) :: right) =
    WardPfaffianContact.pf b n (left ++ v :: right) := by
  simp only [matches_pruned]
  apply WardPfaffianContact.shear_of_additive_alternating (pfList b n) left right
  · exact pf_add_slot b skew leftAdd n left right
  · exact zeroRight
  · exact eval_duplicate (pfList b n) (pf_alternates b skew n) left right
  · exact h

#print axioms remove_anticomm
#print axioms remove_by_index
#print axioms pruned_swap
#print axioms pruned_shear

end PfaffianAlternation
