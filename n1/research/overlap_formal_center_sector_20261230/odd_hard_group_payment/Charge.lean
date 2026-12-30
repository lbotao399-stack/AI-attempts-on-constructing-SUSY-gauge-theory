import Attach

/-! Column charging and the remaining-flag recurrence.
Costs are natural numbers, for use after clearing denominators. -/
namespace HardPayment
open HardAttachment
variable {X Y : Type}

theorem total_mono_on (xs : List X) (f g : X → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : total f xs ≤ total g xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem interchange (xs : List X) (ys : List Y) (c : X → Y → Nat) :
    total (fun x => total (c x) ys) xs =
    total (fun y => total (fun x => c x y) xs) ys := by
  induction xs with
  | nil => simp [total, total_zero]
  | cons x xs ih =>
    simp only [total, ih]
    exact (total_add (c x) (fun y => total (fun u => c u y) xs) ys).symm

/-- A single input list, regardless of how many products a K meets. -/
theorem column_charge (xs : List X) (ys : List Y) (out localCost : X → Nat)
    (cost : X → Y → Nat) (input : Y → Nat) (reuse : Nat)
    (hrow : ∀ x ∈ xs, out x ≤ localCost x + total (cost x) ys)
    (hcol : ∀ y ∈ ys, total (fun x => cost x y) xs ≤ input y * reuse) :
    total out xs ≤ total localCost xs + total input ys * reuse := by
  have h := total_mono_on xs out (fun x => localCost x + total (cost x) ys) hrow
  rw [total_add, interchange] at h
  have h' := total_mono_on ys (fun y => total (fun x => cost x y) xs)
      (fun y => input y * reuse) hcol
  rw [total_scale] at h'
  omega

theorem keep_reserves (M a b Z I U : Nat)
    (ha : a ≤ M) (hb : b ≤ M) (h : M * U ≤ a * Z + b * I) :
    M * U + (M - a) * Z + (M - b) * I ≤ M * (Z + I) := by
  have ha' := congrArg (fun v => v * Z) (Nat.sub_add_cancel ha)
  have hb' := congrArg (fun v => v * I) (Nat.sub_add_cancel hb)
  simp only [Nat.add_mul] at ha' hb'
  rw [Nat.mul_add]
  omega

/-- Many nonsmall groups pay a linear multiple of the side each. -/
theorem group_count (ks : List Nat) (R n : Nat)
    (h : ∀ k ∈ ks, 0 < k ∧ n ≤ 4 * (4 * R * (k - 1) + 2 * R)) :
    ks.length * n ≤ 16 * R * total id ks := by
  induction ks with
  | nil => simp [total]
  | cons k ks ih =>
    obtain ⟨hk,hk'⟩ := h k (by simp)
    have h0 : 4 * R * (k - 1) + 4 * R = 4 * R * k := by
      rw [← Nat.mul_succ, show (k - 1).succ = k by omega]
    have h1 : n ≤ 16 * R * k := by
      rw [show 16 * R * k = 4 * (4 * R * k) by simp [← Nat.mul_assoc]]
      omega
    rw [List.length_cons, Nat.add_mul, Nat.one_mul, total, Nat.mul_add, Nat.add_comm]
    exact Nat.add_le_add h1 (ih fun y hy => h y (by simp [hy]))

/-- State carries uncovered flags and earlier exclusions.
Each row branches at one required flag with common denominator D. -/
structure Model (X : Type) where
  done : X → Bool
  choices : X → List (Nat × X)

namespace Model
variable (m : Model X)

def value (D : Nat) : Nat → X → Nat
  | 0, x => if m.done x then 1 else 0
  | k+1, x => if m.done x then D^(k+1)
       else total (fun p => p.1 * value D k p.2) (m.choices x)

theorem first_power (D k : Nat) (x : X) (hx : m.done x = false)
    (ih : ∀ y, m.value D k y ≤ D^k) :
    m.value D (k+1) x ≤ total Prod.fst (m.choices x) * D^k := by
  rw [value, hx, if_neg (by decide), ← total_scale]
  exact total_mono _ _ _ fun p => Nat.mul_le_mul_left p.1 (ih p.2)

theorem all_costs (D : Nat) (h : ∀ x, m.done x = false →
    total Prod.fst (m.choices x) ≤ D) (k : Nat) (x : X) :
    m.value D k x ≤ D^k := by
  induction k generalizing x with
  | zero => simp only [value, Nat.pow_zero]; split <;> omega
  | succ k ih =>
    cases hx : m.done x with
    | true => simp [value, hx]
    | false =>
      apply Nat.le_trans (m.first_power D k x hx ih)
      rw [Nat.pow_succ, Nat.mul_comm (D^k)]
      exact Nat.mul_le_mul_right _ (h x hx)

theorem forced (D B : Nat) (hB : B ≤ D) (h : ∀ x, m.done x = false →
    total Prod.fst (m.choices x) ≤ B) (k : Nat) (x : X)
    (hx : m.done x = false) : m.value D (k+1) x ≤ B * D^k := by
  have hd : ∀ y, m.done y = false → total Prod.fst (m.choices y) ≤ D :=
    fun y hy => Nat.le_trans (h y hy) hB
  exact Nat.le_trans (m.first_power D k x hx (m.all_costs D hd k))
    (Nat.mul_le_mul_right _ (h x hx))

end Model
end HardPayment
