import Std

/- One-sided Haar orbit comparison. Natural amplitudes in one common
   unit, and a certificate of the rounded *untruncated* forward maximal
   average on a finite string. Truncated averages can only decrease it. -/
namespace QuartetMax

abbrev Row := Nat × Nat
def values (xs : List Row) : Nat := (xs.map Prod.fst).sum

def Cross (l : Nat) (xs : List Row) : Prop :=
  ∃ k : Nat, 0 < k ∧ k ≤ xs.length ∧ l*k ≤ values (xs.take k)

def Correct : List Row → Prop
  | [] => True
  | (x,m)::xs => (∀ l, 0 < l → (l ≤ m ↔ Cross l ((x,m)::xs))) ∧ Correct xs

def bank (l : Nat) : List Row → Nat
  | [] => 0
  | (x,_)::xs => x + bank l xs - l

theorem prefixBound (l : Nat) (xs : List Row) (k : Nat) (h : k ≤ xs.length) :
    values (xs.take k) ≤ bank l xs + l*k := by
  induction xs generalizing k with
  | nil => simp [values,bank]
  | cons p xs ih =>
    obtain ⟨x,m⟩ := p
    cases k with
    | zero => simp [values]
    | succ k =>
      have h' : k ≤ xs.length := by simpa using h
      have ha := ih k h'
      simp only [List.take_succ_cons,bank,Nat.mul_succ]
      change x + values (xs.take k) ≤ _ + _
      omega

theorem reach (l : Nat) (xs : List Row) :
    ∃ k ≤ xs.length, bank l xs + l*k ≤ values (xs.take k) := by
  induction xs with
  | nil => exact ⟨0,by decide,by simp [bank,values]⟩
  | cons p xs ih =>
    obtain ⟨x,m⟩ := p
    obtain ⟨k,hk,hi⟩ := ih
    by_cases step : l ≤ x + bank l xs
    · refine ⟨k+1,by simpa using hk,?_⟩
      simp only [List.take_succ_cons,bank,Nat.mul_succ]
      change _ ≤ x + values (xs.take k)
      omega
    · exact ⟨0,by simp,by simp [bank,values,Nat.sub_eq_zero_of_le (Nat.le_of_not_ge step)]⟩

theorem crossing (l x m : Nat) (xs : List Row) :
    Cross l ((x,m)::xs) ↔ l ≤ x + bank l xs := by
  constructor
  · rintro ⟨k,hk,hb,hu⟩
    cases k with
    | zero => omega
    | succ k =>
      have hp := prefixBound l xs k (by simpa using hb)
      simp only [List.take_succ_cons,Nat.mul_succ] at hu
      change _ ≤ x + values (xs.take k) at hu
      omega
  · intro step
    obtain ⟨k,hk,hi⟩ := reach l xs
    refine ⟨k+1,by omega,by simpa using hk,?_⟩
    simp only [List.take_succ_cons,Nat.mul_succ]
    change _ ≤ x + values (xs.take k)
    omega

def total (f : Row → Nat) (xs : List Row) : Nat := (xs.map f).sum

def bill (l : Nat) (p : Row) : Nat := if l ≤ p.2 then l else 0

def cash (l : Nat) (p : Row) : Nat := if l ≤ p.2 then p.1 else 0

theorem threshold (l : Nat) (hl : 0 < l) (xs : List Row) (cert : Correct xs) :
    total (bill l) xs + bank l xs ≤ total (cash l) xs := by
  induction xs with
  | nil => simp [total,bank]
  | cons p xs ih =>
    obtain ⟨x,m⟩ := p
    simp only [Correct] at cert
    have hi := ih cert.2
    have step := (cert.1 l hl).trans (crossing l x m xs)
    change bill l (x,m) + total (bill l) xs + (x + bank l xs - l) ≤
        cash l (x,m) + total (cash l) xs
    by_cases hm : l ≤ m
    · simp only [bill,cash,hm,if_true]
      omega
    · simp only [bill,cash,hm,if_false]
      omega

def layers (f : Nat → Row → Nat) : Nat → Row → Nat
  | 0, _ => 0
  | t+1, p => layers f t p + f (t+1) p

theorem advance (f : Nat → Row → Nat) (t : Nat) (xs : List Row) :
    total (layers f (t+1)) xs = total (layers f t) xs + total (f (t+1)) xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    change layers f (t+1) p + total (layers f (t+1)) xs =
      layers f t p + total (layers f t) xs + (f (t+1) p + total (f (t+1)) xs)
    rw [ih,layers]
    omega

theorem layerCost (t : Nat) (xs : List Row) (cert : Correct xs) :
    total (layers bill t) xs ≤ total (layers cash t) xs := by
  induction t with
  | zero => simp [layers]
  | succ t ih =>
    rw [advance,advance]
    have h := threshold (t+1) (by omega) xs cert
    omega

theorem layerId (t x m : Nat) :
    2 * layers bill t (x,m) = (min t m)^2 + min t m ∧
    layers cash t (x,m) = x * min t m := by
  induction t with
  | zero => simp [layers]
  | succ t ih =>
    by_cases h : t+1 ≤ m
    · have h' : t ≤ m := by omega
      simp only [Nat.min_eq_left h'] at ih
      simp only [layers,bill,cash,Nat.min_eq_left h,h,if_true,Nat.pow_two,Nat.mul_succ,Nat.succ_mul]
      simp only [Nat.pow_two] at ih
      omega
    · have h' : m ≤ t := by omega
      have hh : m ≤ t+1 := by omega
      simp only [Nat.min_eq_right h'] at ih
      simpa only [layers,bill,cash,Nat.min_eq_right hh,h,if_false,Nat.add_zero] using ih

theorem young (x m : Nat) : 4*(x*m) ≤ 4*x^2 + m^2 := by
  rcases Nat.le_total (2*x) m with h|h
  · have hm := Nat.mul_le_mul_left m h
    have hd := Nat.mul_le_mul_right (m-2*x) h
    rw [Nat.mul_sub, Nat.mul_sub] at hd
    have hp := Nat.mul_le_mul_left (2*x) h
    simp only [Nat.pow_two,Nat.mul_left_comm m 2,Nat.mul_comm m x,
      Nat.mul_assoc,Nat.mul_left_comm x 2] at *
    omega
  · have hd := Nat.mul_le_mul_right (2*x-m) h
    rw [Nat.mul_sub, Nat.mul_sub] at hd
    have hp := Nat.mul_le_mul_left m h
    have hq := Nat.mul_le_mul_left (2*x) h
    simp only [Nat.pow_two,Nat.mul_left_comm m 2,Nat.mul_comm m x,
      Nat.mul_assoc,Nat.mul_left_comm x 2] at *
    omega

theorem accounting (xs : List Row) (t : Nat) (bound : ∀ p ∈ xs, p.2 ≤ t) :
    total (fun p => p.2^2) xs + 4*total (layers cash t) xs ≤
      4*total (layers bill t) xs + 4*total (fun p => p.1^2) xs := by
  induction xs with
  | nil => simp [total]
  | cons p xs ih =>
    obtain ⟨x,m⟩ := p
    have h : m ≤ t := bound (x,m) (by simp)
    have hi := ih (by intro p hp; exact bound p (List.mem_cons_of_mem _ hp))
    have hv := layerId t x m
    rw [Nat.min_eq_right h] at hv
    have hy := young x m
    simp only [total,List.map_cons,List.sum_cons] at *
    omega

theorem element (p : Row) (xs : List Row) (h : p ∈ xs) : p.2 ≤ total Prod.snd xs := by
  induction xs with
  | nil => simp at h
  | cons q xs ih =>
    change p.2 ≤ q.2 + total Prod.snd xs
    rcases List.mem_cons.mp h with eq|tail
    · exact eq ▸ Nat.le_add_right _ _
    · exact Nat.le_trans (ih tail) (Nat.le_add_left _ _)

theorem maximal (xs : List Row) (cert : Correct xs) :
    total (fun p => p.2^2) xs ≤ 4*total (fun p => p.1^2) xs := by
  let t := total Prod.snd xs
  have bound : ∀ p ∈ xs, p.2 ≤ t := by
    intro p hp
    exact element p xs hp
  have hc := layerCost t xs cert
  have ha := accounting xs t bound
  omega

end QuartetMax
