import Std

/- Clear coefficient denominators before applying interpolate.
   The integer quotient is used only on divisible differences. -/
namespace Reading

def evalAt : List Int → Int → Int
  | [], _ => 0
  | c::cs, x => c + x * evalAt cs x

def difference (a : Int) : List Int → List Int
  | [] => []
  | [_] => []
  | _::b::cs => evalAt (b::cs) a :: difference a (b::cs)

theorem smaller (a : Int) (cs : List Int) :
    (difference a cs).length = cs.length - 1 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases cs with
    | nil => rfl
    | cons b bs =>
      rw [difference,List.length_cons,ih]
      simp

theorem remainder (a x : Int) (cs : List Int) :
    evalAt cs x - evalAt cs a = (x-a) * evalAt (difference a cs) x := by
  induction cs with
  | nil => simp [difference,evalAt]
  | cons c cs ih =>
    cases cs with
    | nil => simp [difference,evalAt]
    | cons b bs =>
      rw [difference]
      change c + x * evalAt (b::bs) x - (c + a * evalAt (b::bs) a) = (x-a)*(evalAt (b::bs) a + x * evalAt (difference a (b::bs)) x)
      rw [Int.mul_add,
        Int.mul_left_comm (x-a) x,← ih,Int.sub_mul,Int.mul_sub]
      omega

def recover : List Int → (Int → Int) → Int
  | [], _ => 0
  | a::tail, f => f a - a * recover tail (fun x => (f x - f a)/(x-a))

theorem interpolate (nodes cs : List Int) (f : Int → Int)
    (h : nodes.Nodup) (size : cs.length ≤ nodes.length)
    (samples : ∀ x ∈ nodes, f x = evalAt cs x) :
    recover nodes f = evalAt cs 0 := by
  induction nodes generalizing cs f with
  | nil =>
    cases cs with
    | nil => rfl
    | cons c cs => simp at size
  | cons a xs ih =>
    have ha := samples a (by simp)
    obtain ⟨hs,ht⟩ := List.nodup_cons.mp h
    have deg : (difference a cs).length ≤ xs.length := by
      rw [smaller]
      rw [List.length_cons] at size
      omega
    have step : ∀ x ∈ xs, (f x-f a)/(x-a) = evalAt (difference a cs) x := by
      intro x hx
      have ne : x-a ≠ 0 := by
        intro he
        have e : x = a := by omega
        exact hs (e ▸ hx)
      rw [ha,samples x (List.mem_cons_of_mem _ hx),remainder]
      exact Int.mul_ediv_cancel_left _ ne
    rw [recover,ih _ _ ht deg step,ha]
    have r := remainder a 0 cs
    rw [Int.zero_sub,Int.neg_mul] at r
    omega

end Reading
