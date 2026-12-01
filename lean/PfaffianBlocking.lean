import PfaffianAlternation

namespace PfaffianBlocking
open PfaffianAlternation

variable {V : Type} (b : V → V → Int)

theorem remove_orthogonal_tail (x : V) (f : List V → Int)
    (p r : List V) (hz : ∀ y ∈ r, b x y = 0) :
    removeSigned b x f (p ++ r) =
      removeSigned b x (fun l => f (l ++ r)) p := by
  have zeroTail (f : List V → Int) (r : List V) (h : ∀ y ∈ r, b x y = 0) :
      removeSigned b x f r = 0 := by
    induction r generalizing f with
    | nil => rfl
    | cons z r ih =>
      simp only [removeSigned, h z List.mem_cons_self, Int.zero_mul,
        ih (fun l => f (z :: l)) (fun y hy => h y (List.mem_cons_of_mem z hy)), Int.sub_zero]
  induction p generalizing f with
  | nil => exact zeroTail f r hz
  | cons z p ih =>
    simp only [List.cons_append, removeSigned, ih]

/-- Ordered multiplication for an orthogonal concatenation of even lists. -/
theorem pf_concat (k ell : Nat) (p r : List V)
    (hp : p.length = 2*k)
    (hz : ∀ x ∈ p, ∀ y ∈ r, b x y = 0) :
    pfList b (k+ell) (p ++ r) = pfList b k p * pfList b ell r := by
  induction k generalizing p with
  | zero =>
    have hn : p = [] := List.length_eq_zero_iff.mp (by omega)
    subst p
    simp [pfList]
  | succ k ih =>
    cases p with
    | nil => simp only [List.length_nil] at hp; omega
    | cons z p =>
      have hfuel : k+1+ell = k+ell+1 := by omega
      rw [hfuel]
      simp only [List.cons_append, pfList]
      rw [remove_orthogonal_tail b z _ p r (hz z List.mem_cons_self)]
      have hm (l : List V) (hl : l.length + 1 = p.length) (hmem : ∀ x ∈ l, x ∈ p) :
          pfList b (k+ell) (l ++ r) = pfList b k l * pfList b ell r :=
        ih l (by simp only [List.length_cons] at hp; omega)
          (fun x hx => hz x (List.mem_cons_of_mem z (hmem x hx)))
      have lift (f g : List V → Int) (p : List V)
          (h : ∀ l, (∀ x ∈ l, x ∈ p) → l.length + 1 = p.length → f l = g l) :
          removeSigned b z f p = removeSigned b z g p := by
        induction p generalizing f g with
        | nil => rfl
        | cons v p' sub =>
          simp only [removeSigned, h p' (fun x hx => List.mem_cons_of_mem v hx) rfl]
          rw [sub (fun l => f (v :: l)) (fun l => g (v :: l))]
          intro l hmem hl
          apply h
          · intro x hx
            rcases List.mem_cons.mp hx with eq | hx
            · subst x
              exact List.mem_cons_self
            · exact List.mem_cons_of_mem v (hmem x hx)
          · simp only [List.length_cons]; omega
      rw [lift _ (fun l => pfList b k l * pfList b ell r) p
        (fun l hmem hl => hm l hl hmem)]
      have hcomm : (fun l => pfList b k l * pfList b ell r) =
          (fun l => pfList b ell r * pfList b k l) := funext fun _ => Int.mul_comm _ _
      rw [hcomm, remove_scale, Int.mul_comm]

#print axioms pf_concat


theorem remove_homogeneous (scale : Int → V → V)
    (hscale : ∀ c x y, b (scale c x) y = c * b x y)
    (c : Int) (x : V) (f : List V → Int) (l : List V) :
    removeSigned b (scale c x) f l = c * removeSigned b x f l := by
  induction l generalizing f with
  | nil => simp [removeSigned]
  | cons z l ih => simp only [removeSigned, hscale, ih, Int.mul_sub, Int.mul_assoc]

theorem pf_homogeneous (scale : Int → V → V)
    (hscale : ∀ c x y, b (scale c x) y = c * b x y)
    (skew : ∀ x y, b x y = -b y x)
    (n : Nat) (p r : List V) (c : Int) (x : V) :
    pfList b n (p ++ scale c x :: r) = c * pfList b n (p ++ x :: r) := by
  have gen (q r : List V) :
      pfList b n (q.reverse ++ scale c x :: r) =
        c * pfList b n (q.reverse ++ x :: r) := by
    induction q generalizing r with
    | nil =>
      cases n with
      | zero => simp [pfList]
      | succ n => exact remove_homogeneous b scale hscale c x _ r
    | cons z q ih =>
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      rw [pf_alternates b skew n q.reverse z (scale c x) r,
        pf_alternates b skew n q.reverse z x r, ih (z::r), Int.mul_neg]
  simpa using gen p.reverse r

def weighted [Add V] [Zero V] (scale : Int → V → V) (terms : List (Int × V)) : V :=
  terms.foldr (fun (c,x) v => scale c x + v) 0

theorem weighted_shear [Add V] [Zero V] (scale : Int → V → V)
    (hscale : ∀ c x y, b (scale c x) y = c * b x y)
    (skew : ∀ x y, b x y = -b y x)
    (leftAdd : ∀ x y z, b (x+y) z = b x z + b y z)
    (zeroRight : ∀ x : V, x + 0 = x)
    (n : Nat) (p r : List V) (x : V) (terms : List (Int × V))
    (hs : ∀ t ∈ terms, t.2 ∈ p) :
    pfList b n (p ++ (x + weighted scale terms) :: r) = pfList b n (p ++ x :: r) := by
  induction terms with
  | nil => simp [weighted, zeroRight]
  | cons t ts ih =>
    obtain ⟨c,v⟩ := t
    have vanish : pfList b n (p ++ v :: r) = 0 :=
      eval_duplicate (pfList b n) (pf_alternates b skew n) p r v
        (hs (c,v) List.mem_cons_self)
    simp only [weighted, List.foldr_cons]
    rw [pf_add_slot b skew leftAdd n p r x, pf_add_slot b skew leftAdd n p r (scale c v),
      pf_homogeneous b scale hscale skew n p r c v, vanish, Int.mul_zero, Int.zero_add]
    have h := ih (fun t ht => hs t (List.mem_cons_of_mem _ ht))
    rw [pf_add_slot b skew leftAdd n p r x] at h
    exact h

#print axioms pf_homogeneous
#print axioms weighted_shear


abbrev Column (V : Type) := V × List (Int × V)

def shifted [Add V] [Zero V] (scale : Int → V → V) (c : Column V) : V :=
  c.1 + weighted scale c.2

theorem shear_columns [Add V] [Zero V] (scale : Int → V → V)
    (hscale : ∀ c x y, b (scale c x) y = c * b x y)
    (skew : ∀ x y, b x y = -b y x)
    (leftAdd : ∀ x y z, b (x+y) z = b x z + b y z)
    (zeroRight : ∀ x : V, x + 0 = x)
    (n : Nat) (p : List V) (cols : List (Column V))
    (hs : ∀ c ∈ cols, ∀ t ∈ c.2, t.2 ∈ p) :
    pfList b n (p ++ cols.map (shifted scale)) =
      pfList b n (p ++ cols.map Prod.fst) := by
  have go (r : List V) (cs : List (Column V)) (hr : ∀ x ∈ p, x ∈ r)
      (hc : ∀ c ∈ cs, ∀ t ∈ c.2, t.2 ∈ p) :
      pfList b n (r ++ cs.map (shifted scale)) =
        pfList b n (r ++ cs.map Prod.fst) := by
    induction cs generalizing r with
    | nil => rfl
    | cons c cs ih =>
      simp only [List.map_cons]
      have eq := ih (r ++ [shifted scale c])
        (fun x hx => List.mem_append_left _ (hr x hx))
        (fun y hy => hc y (List.mem_cons_of_mem c hy))
      simp only [List.append_assoc, List.singleton_append] at eq
      rw [eq]
      exact weighted_shear b scale hscale skew leftAdd zeroRight n r (cs.map Prod.fst)
        c.1 c.2 (fun t ht => hr t.2 (hc c List.mem_cons_self t ht))
  exact go p cols (fun _ h => h) hs

/-- Witnessed split: shift trailing vectors by earlier vectors until the
two blocks are orthogonal. No invertibility or determinant condition. -/
theorem witnessed_split [Add V] [Zero V] (scale : Int → V → V)
    (hscale : ∀ c x y, b (scale c x) y = c * b x y)
    (skew : ∀ x y, b x y = -b y x)
    (leftAdd : ∀ x y z, b (x+y) z = b x z + b y z)
    (zeroRight : ∀ x : V, x + 0 = x)
    (k ell : Nat) (p : List V) (cols : List (Column V))
    (hp : p.length = 2*k)
    (hs : ∀ c ∈ cols, ∀ t ∈ c.2, t.2 ∈ p)
    (hzero : ∀ x ∈ p, ∀ c ∈ cols, b x (shifted scale c) = 0) :
    WardPfaffianContact.pf b (k+ell) (p ++ cols.map Prod.fst) =
      WardPfaffianContact.pf b k p *
        WardPfaffianContact.pf b ell (cols.map (shifted scale)) := by
  simp only [matches_pruned]
  rw [← shear_columns b scale hscale skew leftAdd zeroRight (k+ell) p cols hs]
  apply pf_concat b k ell p _ hp
  intro x hx y hy
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
  exact hzero x hx c hc

#print axioms witnessed_split


-- Exact singular-kinetic regression. The site borders are multiplied by 2
-- entrywise to clear denominators. The two pivot Pfaffians are both 2.
section SingularFixture
open WardPfaffianContact (evalMatrix)
private def fine2 : List (List Int) := [[0,0,0,0,1,0],[0,0,0,0,0,1],[0,0,0,1,0,0],[0,0,-1,0,0,0],[-1,0,0,0,0,0],[0,-1,0,0,0,0]]
private def siteDouble2 : List (List Int) := [[0,0,2,0],[0,0,0,2],[-2,0,0,-1],[0,-2,1,0]]
private def aug2 : List (List Int) := [[0,2,0,0,0,-2,1,0],[-2,0,0,0,2,0,0,1],[0,0,0,1,0,0,0,0],[0,0,-1,0,0,0,0,0],[0,-2,0,0,0,2,0,0],[2,0,0,0,-2,0,0,0],[-1,0,0,0,0,0,0,0],[0,-1,0,0,0,0,0,0]]
private def fine4 : List (List Int) := [[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,1,0,0,1,0],[0,0,-1,0,0,0,0,1],[-1,0,0,0,0,0,0,0],[0,-1,0,0,0,0,0,0],[0,0,-1,0,0,0,0,0],[0,0,0,-1,0,0,0,0]]
private def siteDouble4 : List (List Int) := [[0,0,2,0,0,0],[0,0,0,2,0,0],[-2,0,0,-1,0,0],[0,-2,1,0,0,0],[0,0,0,0,0,-2],[0,0,0,0,2,0]]
private def aug4 : List (List Int) := [[0,2,0,0,0,-2,1,0,0,0],[-2,0,0,0,2,0,0,1,0,0],[0,0,0,1,0,0,0,0,1,0],[0,0,-1,0,0,0,0,0,0,1],[0,-2,0,0,0,2,0,0,0,0],[2,0,0,0,-2,0,0,0,0,0],[-1,0,0,0,0,0,0,0,0,0],[0,-1,0,0,0,0,0,0,0,0],[0,0,-1,0,0,0,0,0,0,0],[0,0,0,-1,0,0,0,0,0,0]]
private def siteDoubleNoLastContact : List (List Int) := [[0,0,2,0,0,0],[0,0,0,2,0,0],[-2,0,0,-1,0,0],[0,-2,1,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]]

theorem singular_two :
    evalMatrix fine2 = -1 ∧ evalMatrix siteDouble2 = -4 ∧ evalMatrix aug2 = -2 := by decide

theorem singular_four :
    evalMatrix fine4 = 1 ∧ evalMatrix siteDouble4 = 8 ∧ evalMatrix aug4 = 2 ∧
      evalMatrix siteDoubleNoLastContact = 0 := by decide

#print axioms singular_two
#print axioms singular_four
end SingularFixture

end PfaffianBlocking
