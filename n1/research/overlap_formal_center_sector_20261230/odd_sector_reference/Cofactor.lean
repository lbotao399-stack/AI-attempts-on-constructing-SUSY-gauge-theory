import Std

/-!
Exact path dispersion, ordered cofactor restrictions and charge filters.
The scalar identities use integer coordinates after clearing denominators.
A row may have repeated values and may contain either sign. Rows represent
real components of transported samples, not independently drawn fields.
-/

namespace OddTest

def sq (t : Int) := t*t

theorem sq_nn (t : Int) : 0 ≤ sq t := by
  by_cases h : 0 ≤ t
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem sq_null (t : Int) : sq t = 0 ↔ t = 0 := by
  simp only [sq, Int.mul_eq_zero, or_self]

/-- The two rows on the input line are (a,b),(-conj b,conj a). -/
structure C where
  re : Int
  im : Int

def conj (z : C) : C := ⟨z.re,-z.im⟩
def mul (x y : C) : C :=
  ⟨x.re*y.re-x.im*y.im, x.re*y.im+x.im*y.re⟩
def sub (x y : C) : C := ⟨x.re-y.re,x.im-y.im⟩
def neg (x : C) : C := ⟨-x.re,-x.im⟩
def pairedMinor (a b : C) := sub (mul a (conj a)) (mul b (neg (conj b)))
def lineEnergy (a b : C) := sq a.re + sq a.im + sq b.re + sq b.im

theorem cofactor_coordinates (a b : C) :
    pairedMinor a b = ⟨lineEnergy a b,0⟩ := by
  cases a with | mk r i =>
    cases b with | mk s j =>
      simp only [pairedMinor,sub,mul,conj,neg,lineEnergy,sq,Int.neg_neg,Int.mul_neg,
        Int.mul_comm i r,Int.mul_comm j s]
      congr 1 <;> omega

theorem line_nn (a b : C) : 0 ≤ lineEnergy a b := by
  have := sq_nn a.re
  have := sq_nn a.im
  have := sq_nn b.re
  have := sq_nn b.im
  unfold lineEnergy
  omega

/-- For a complete output frame, each sign-corrected determinant contributes
four real squares. -/
def traceMinor (rows : List (C × C)) :=
  (rows.map (fun z => (pairedMinor z.1 z.2).re)).sum
def coordinates (rows : List (C × C)) :=
  rows.flatMap (fun z => [z.1.re,z.1.im,z.2.re,z.2.im])
def normSq (v : List Int) := (v.map sq).sum

theorem trace_coordinates (rows : List (C × C)) :
    traceMinor rows = normSq (coordinates rows) := by
  induction rows with
  | nil => rfl
  | cons z l ih =>
    simp only [traceMinor,coordinates,normSq,List.map_cons,List.sum_cons,List.flatMap_cons,
        List.cons_append,List.nil_append, cofactor_coordinates,lineEnergy] at ih ⊢
    omega

theorem norm_nn (v : List Int) : 0 ≤ normSq v := by
  induction v with
  | nil => exact Int.le_refl 0
  | cons x l ih =>
    have := sq_nn x
    simp only [normSq,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem adapted_le (a b : C) (rest : List (C × C)) :
    0 ≤ (pairedMinor a b).re ∧ (pairedMinor a b).re ≤ traceMinor ((a,b)::rest) := by
  have hn : 0 ≤ traceMinor rest := by rw [trace_coordinates]; exact norm_nn _
  rw [cofactor_coordinates]
  have h := line_nn a b
  simp only [traceMinor, List.map_cons, List.sum_cons, cofactor_coordinates] at hn ⊢
  omega

def spread (a : Int) (l : List Int) := (l.map (fun y => sq (a-y))).sum

def loss : List Int → Int
  | [] => 0
  | x::xs => spread x xs + loss xs

theorem spread_formula (a : Int) (l : List Int) :
    spread a l = (l.length : Int)*sq a + normSq l - (a*l.sum + a*l.sum) := by
  induction l with
  | nil => simp [spread,normSq]
  | cons x xs ih =>
    simp only [spread, List.map_cons, List.sum_cons, List.length_cons, Int.ofNat_add,
      Int.ofNat_one, normSq, sq] at ih ⊢
    rw [Int.add_mul, Int.one_mul, Int.mul_add a, Int.sub_mul, Int.mul_sub a, Int.mul_sub x,
      Int.mul_comm x a]
    omega

theorem dispersion (l : List Int) :
    sq l.sum + loss l = (l.length : Int)*normSq l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [loss,spread_formula, List.sum_cons,List.length_cons,Int.ofNat_add,Int.ofNat_one]
    have en : normSq (x::xs) = sq x + normSq xs := rfl
    rw [en]
    simp only [sq] at ih ⊢
    rw [Int.add_mul x, Int.mul_add x, Int.mul_add xs.sum, Int.mul_comm xs.sum x,
      Int.add_mul, Int.one_mul, Int.mul_add]
    omega

theorem loss_nn (l : List Int) : 0 ≤ loss l := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    have hn : 0 ≤ spread x xs := by
      have ht := norm_nn (xs.map (fun y => x-y))
      simpa only [spread,normSq,List.map_map,Function.comp_def] using ht
    rw [loss]
    omega

def raw (rows : List (List Int)) := rows.map List.sum
def wasted (rows : List (List Int)) := (rows.map loss).sum
def input (rows : List (List Int)) := (rows.map normSq).sum

theorem channel_exact (rows : List (List Int)) (r : Nat)
    (uniform : ∀ row ∈ rows, row.length = r) :
    normSq (raw rows) + wasted rows = (r : Int)*input rows := by
  induction rows with
  | nil => simp [raw,wasted,input,normSq]
  | cons x xs ih =>
    have h := dispersion x
    rw [uniform x (by simp)] at h
    have k := ih (fun row hr => uniform row (List.mem_cons_of_mem x hr))
    simp only [raw, wasted, input, normSq, List.map_cons, List.sum_cons] at k h ⊢
    rw [Int.mul_add]
    omega

theorem wasted_nn (rows : List (List Int)) : 0 ≤ wasted rows := by
  induction rows with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    have := loss_nn x
    simp only [wasted,List.map_cons,List.sum_cons] at ih ⊢
    omega

/-- Uniform sample count r and column count w = r/L^4. The factor L^3
is the square of the unaveraged smooth prefactor. Each output coordinate
is r times the average before multiplication by L^(3/2). -/
theorem smooth_bound (rows : List (List Int)) (out : List (C × C))
    (L r w : Nat) (fine c : Int)
    (uniform : ∀ row ∈ rows, row.length = r)
    (projected : coordinates out = raw rows)
    (energy : input rows = (w : Int)*fine)
    (multiplicity : L^4*w = r) (hc : 0 ≤ c) :
    c*((L : Int)^4*traceMinor out) ≤ c*((r : Int)^2*fine) := by
  have h := channel_exact rows r uniform
  have g : normSq (raw rows) ≤ (r : Int)*input rows := by
    have := wasted_nn rows
    omega
  rw [trace_coordinates,projected]
  apply Int.mul_le_mul_of_nonneg_left _ hc
  have castFour : (L : Int)^4 = ((L^4 : Nat) : Int) := by
    simp only [Int.pow_succ,Int.pow_zero,Nat.pow_succ,Nat.pow_zero,Int.ofNat_mul,Int.ofNat_one]
  have hl : 0 ≤ (L : Int)^4 := by
    rw [castFour]
    omega
  have k := Int.mul_le_mul_of_nonneg_left g hl
  rw [energy,Int.mul_left_comm ((L:Int)^4) (r:Int),
      ← Int.mul_assoc ((L:Int)^4),castFour, ← Int.ofNat_mul,
      multiplicity, ← Int.mul_assoc] at k
  have sqCast : (r : Int)^2 = (r:Int)*r := by
    simp only [Int.pow_succ,Int.pow_zero,Int.one_mul]
  rw [castFour,sqCast]
  exact k

theorem relative_charge (n holes particles k q : Nat)
    (base : n % 4 = 2) (closed : (n+particles+2*k)%4 = (holes+2*q)%4)
    (neutral : particles%4 = holes%4) :
    (2*k+2*q)%4 = 2 := by omega

theorem active_pair (degree scalar active : Nat)
    (split : degree = scalar + active)
    (charged : degree%4 = 2) (neutral : scalar%4 = 0) :
    active%4 = 2 ∧ 2 ≤ active := by omega

theorem radius_gain (r f paid degree scalar active : Nat)
    (split : degree = scalar + active)
    (charged : degree%4 = 2) (neutral : scalar%4 = 0)
    (hr : 1 ≤ r) (h : r^active * f ≤ paid) :
    r^2 * f ≤ paid := by
  have ha := (active_pair degree scalar active split charged neutral).2
  exact Nat.le_trans (Nat.mul_le_mul_right f (Nat.pow_le_pow_right hr ha)) h

end OddTest
