import PfaffianBlocking

namespace PfaffianScaling
open PfaffianAlternation PfaffianBlocking

variable {V : Type} (b : V → V → Int)

def weightProduct : List (Int × V) → Int
  | [] => 1
  | (c,_) :: l => c * weightProduct l

theorem scale_list (scale : Int → V → V)
    (hscale : ∀ c x y, b (scale c x) y = c * b x y)
    (skew : ∀ x y, b x y = -b y x)
    (n : Nat) (p : List V) (l : List (Int × V)) :
    pfList b n (p ++ l.map fun (c,x) => scale c x) =
      weightProduct l * pfList b n (p ++ l.map Prod.snd) := by
  induction l generalizing p with
  | nil => simp [weightProduct]
  | cons u l ih =>
    obtain ⟨c,x⟩ := u
    simp only [List.map_cons, weightProduct]
    have h := ih (p ++ [scale c x])
    simp only [List.append_assoc, List.singleton_append] at h
    rw [h, pf_homogeneous b scale hscale skew n p _ c x]
    ac_rfl

theorem remove_congr_length (x : V) (f g : List V → Int) (p : List V)
    (h : ∀ l, l.length + 1 = p.length → f l = g l) :
    removeSigned b x f p = removeSigned b x g p := by
  induction p generalizing f g with
  | nil => rfl
  | cons z p ih =>
    simp only [removeSigned, h p rfl]
    rw [ih (fun l => f (z :: l)) (fun l => g (z :: l))]
    intro l hl
    apply h
    simp only [List.length_cons]
    omega

theorem scale_pairing_remove (d : Int) (x : V) (f : List V → Int) (p : List V) :
    removeSigned (fun a c => d * b a c) x f p = d * removeSigned b x f p := by
  induction p generalizing f with
  | nil => simp [removeSigned]
  | cons z p ih =>
    simp only [removeSigned, ih, Int.mul_sub, Int.mul_assoc]

theorem scale_pairing (d : Int) (n : Nat) (p : List V) (hp : p.length = 2*n) :
    pfList (fun a c => d * b a c) n p = d^n * pfList b n p := by
  induction n generalizing p with
  | zero =>
    have e : p = [] := List.length_eq_zero_iff.mp (by omega)
    subst p
    simp [pfList]
  | succ n ih =>
    cases p with
    | nil => simp only [List.length_nil] at hp; omega
    | cons x p =>
      simp only [pfList, scale_pairing_remove]
      rw [remove_congr_length b x _ (fun l => d^n * pfList b n l) p,
        remove_scale, Int.pow_succ]
      · ac_rfl
      · intro l hl
        exact ih l (by simp only [List.length_cons] at hp; omega)

theorem pruned_scale_list (scale : Int → V → V)
    (hscale : ∀ c x y, b (scale c x) y = c * b x y)
    (skew : ∀ x y, b x y = -b y x)
    (n : Nat) (p : List V) (l : List (Int × V)) :
    WardPfaffianContact.pf b n (p ++ l.map fun (c,x) => scale c x) =
      weightProduct l * WardPfaffianContact.pf b n (p ++ l.map Prod.snd) := by
  simpa only [matches_pruned] using scale_list b scale hscale skew n p l

theorem pruned_scale_pairing (d : Int) (n : Nat) (p : List V) (hp : p.length = 2*n) :
    WardPfaffianContact.pf (fun a c => d * b a c) n p =
      d^n * WardPfaffianContact.pf b n p := by
  simpa only [matches_pruned] using scale_pairing b d n p hp

#print axioms pruned_scale_list
#print axioms pruned_scale_pairing

end PfaffianScaling
