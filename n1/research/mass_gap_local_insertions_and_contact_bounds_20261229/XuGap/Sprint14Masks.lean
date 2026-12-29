import XuGap.Sprint14Centered

/-! Deterministic changes of the two Local profiles suffice to impose
equality of two tags at cost one. A strict order test costs at most
one such operation per bit. All sums below are sums of vectors. -/
namespace XuGap.Sprint14

noncomputable section
open scoped Classical

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]

def test (F : I → I → V) (u v : I → ℝ) : V :=
  ∑ x, ∑ y, (u x * v y) • F x y

def Rows (F : I → I → V) (L : ℝ) : Prop :=
  ∀ u v : I → ℝ, (∀ x, |u x| ≤ 1) → (∀ y, |v y| ≤ 1) → ‖test F u v‖ ≤ L

def keep (F : I → I → V) (p : I → I → Prop) (x y : I) :=
  if p x y then F x y else 0

variable {F G : I → I → V} {L K : ℝ}

theorem rowsPlus (hf : Rows F L) (hg : Rows G K) : Rows (F + G) (L + K) := by
  intro u v hu hv
  have e : test (F + G) u v = test F u v + test G u v := by
    simp [test, smul_add, Finset.sum_add_distrib]
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (hf u v hu hv) (hg u v hu hv))

theorem rowsMinus (hf : Rows F L) (hg : Rows G K) : Rows (F - G) (L + K) := by
  intro u v hu hv
  have e : test (F - G) u v = test F u v - test G u v := by
    simp [test, smul_sub, Finset.sum_sub_distrib]
  rw [e]
  exact (norm_sub_le _ _).trans (add_le_add (hf u v hu hv) (hg u v hu hv))

theorem rectangular (hf : Rows F L) (p q : I → Prop) :
    Rows (keep F (fun x y => p x ∧ q y)) L := by
  intro u v hu hv
  let u' : I → ℝ := fun x => if p x then u x else 0
  let v' : I → ℝ := fun y => if q y then v y else 0
  have e : test (keep F (fun x y => p x ∧ q y)) u v = test F u' v' := by
    unfold test
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases hx : p x <;> by_cases hy : q y <;> simp [keep, u', v', hx, hy]
  rw [e]
  apply hf
  · intro x; by_cases hx : p x <;> simp [u', hx, hu]
  · intro y; by_cases hy : q y <;> simp [v', hy, hv]

/-- A joint sign flip projects onto agreeing bits by averaging.
No factor for the number of tags and no new distribution of histories. -/
theorem agreeingBit (hf : Rows F L) (p q : I → Prop) :
    Rows (keep F (fun x y => p x ↔ q y)) L := by
  intro u v hu hv
  let u' : I → ℝ := fun x => if p x then u x else -u x
  let v' : I → ℝ := fun y => if q y then v y else -v y
  have hu' : ∀ x, |u' x| ≤ 1 := by
    intro x; by_cases hx : p x <;> simp [u', hx, hu]
  have hv' : ∀ y, |v' y| ≤ 1 := by
    intro y; by_cases hy : q y <;> simp [v', hy, hv]
  have e : (2 : ℝ) • test (keep F (fun x y => p x ↔ q y)) u v =
      test F u v + test F u' v' := by
    simp only [test, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases hx : p x <;> by_cases hy : q y <;>
      simp [keep, u', v', hx, hy, two_smul]
  have b := (norm_add_le _ _).trans (add_le_add (hf u v hu hv) (hf u' v' hu' hv'))
  rw [← e, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at b
  linarith

theorem sameTag (hf : Rows F L) (p q : I → ℕ) :
    Rows (keep F (fun x y => p x = q y)) L := by
  have step (s : Finset ℕ) :
      Rows (keep F (fun x y => ∀ i ∈ s, (p x = i ↔ q y = i))) L := by
    induction s using Finset.induction_on with
    | empty =>
      convert hf using 1
      funext x y
      simp [keep]
    | @insert i s _ ih =>
      have h := agreeingBit ih (fun x => p x = i) (fun y => q y = i)
      convert h using 1
      funext x y
      simp only [keep, Finset.forall_mem_insert]
      by_cases a : (p x = i ↔ q y = i) <;> simp only [a, true_and, false_and, if_true, if_false]
      split_ifs <;> rfl
  have h := step (Finset.univ.image p)
  have eq (x y : I) :
      (∀ i ∈ Finset.univ.image p, (p x = i ↔ q y = i)) ↔ p x = q y := by
    constructor
    · intro hh
      exact ((hh _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))).mp rfl).symm
    · intro he i _; rw [he]
  simpa only [keep, eq] using h

/-- k bits suffice even when the order cut joins sites of overlapping
physical supports. Compare the higher bits first. -/
theorem orderMask (hf : Rows F L) (k : ℕ) (p q : I → ℕ)
    (hp : ∀ x, p x < 2^k) (hq : ∀ y, q y < 2^k) :
    Rows (keep F (fun x y => p x < q y)) (k * L) := by
  induction k generalizing p q with
  | zero =>
    have z (y) : q y = 0 := by simpa using hq y
    intro u v _ _
    simp [test, keep, z]
  | succ k ih =>
    have hp' (x) : p x / 2 < 2^k := by have h := hp x; rw [pow_succ] at h; omega
    have hq' (y) : q y / 2 < 2^k := by have h := hq y; rw [pow_succ] at h; omega
    have hi := ih _ _ hp' hq'
    have lo := rectangular (sameTag hf (fun x => p x / 2) (fun y => q y / 2))
      (fun x => p x % 2 = 0) (fun y => q y % 2 = 1)
    rw [Nat.cast_succ, add_mul, one_mul]
    convert rowsPlus hi lo using 1
    funext x y
    simp only [Pi.add_apply, keep]
    split_ifs <;> first | omega | simp

end

end XuGap.Sprint14

#print axioms XuGap.Sprint14.rowsPlus
#print axioms XuGap.Sprint14.rowsMinus
#print axioms XuGap.Sprint14.rectangular
#print axioms XuGap.Sprint14.agreeingBit
#print axioms XuGap.Sprint14.sameTag
#print axioms XuGap.Sprint14.orderMask
