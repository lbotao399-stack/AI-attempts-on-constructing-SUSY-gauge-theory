import Std

/- Arithmetic statements with a common integer scale.
   The alternating parity contrast uses unnormalized sums. -/
namespace CutParity

abbrev Observation := List Bool → Int

def contrast : Nat → Observation → Int
  | 0, f => f []
  | k+1, f => contrast k (fun bs => f (false::bs)) -
              contrast k (fun bs => f (true::bs))

def misses : Nat → Observation → Prop
  | 0, _ => False
  | k+1, f => (∀ bs, f (false :: bs) = f (true :: bs)) ∨
      (misses k (fun bs => f (false::bs)) ∧ misses k (fun bs => f (true::bs)))

theorem ignored (k : Nat) (f : Observation) (h : misses k f) : contrast k f = 0 := by
  induction k generalizing f with
  | zero => simp [misses] at h
  | succ k ih =>
    rw [contrast]
    rw [misses] at h
    rcases h with a | ⟨b,c⟩
    · have eq : (fun bs => f (false::bs)) = fun bs => f (true::bs) := funext a
      rw [eq, Int.sub_self]
    · rw [ih _ b,ih _ c, Int.sub_self]

theorem linear (k : Nat) (f g : Observation) :
    contrast k (fun bs => f bs + g bs) = contrast k f + contrast k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    rw [contrast,contrast,contrast,ih (fun bs => f (false::bs)) (fun bs => g (false::bs)),
      ih (fun bs => f (true::bs)) (fun bs => g (true::bs))]
    omega

def patches : List Observation → Observation
  | [] => fun _ => 0
  | f::fs => fun bs => f bs + patches fs bs

theorem cancellation (k : Nat) (fs : List Observation) (h : ∀ f ∈ fs, misses k f) :
    contrast k (patches fs) = 0 := by
  induction fs with
  | nil =>
    suffices hz : contrast k (fun _ => 0) = 0 from hz
    cases k with
    | zero => rfl
    | succ k => rw [contrast,Int.sub_self]
  | cons f fs ih =>
    rw [patches,linear, ignored k f (h f (by simp)),
      ih (fun g hg => h g (by simp [hg])), Int.add_zero]

theorem twoCuts (Y : Observation) (fs : List Observation)
    (h : ∀ f ∈ fs, misses 2 f) (m : Int)
    (sep : Y [false,true]+Y [true,false]-Y [false,false]-Y [true,true] ≥ m) :
    ∃ a b : Bool, 4 * (Y [a,b] - patches fs [a,b]).natAbs ≥ m := by
  have hz := cancellation 2 fs h
  simp [contrast] at hz
  apply Classical.byContradiction
  intro hn
  have h' (a b : Bool) : ¬ (4 * (Y [a,b] - patches fs [a,b]).natAbs ≥ m) :=
    fun hm => hn ⟨a,b,hm⟩
  have h00 := h' false false
  have h01 := h' false true
  have h10 := h' true false
  have h11 := h' true true
  omega

end CutParity
