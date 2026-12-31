import SectorGap.AxialReturn

/-!
# Erasing the last block of two derivative strings

The prefixes need only leave one coordinate unchanged. They may
move in all the other directions, with arbitrary color transport.
-/

noncomputable section
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2SpinReality
open LatticeMove LatticeGap LatticeDag.Ordered
open scoped Matrix
namespace SectorGap.LocalOrder.Blocks

variable {n : ℕ} [NeZero n] {μ : Fin 4}

def Fixed (μ : Fin 4) (M : Op n) : Prop :=
  ∀ i j, M i j ≠ 0 → coord i.1 μ = coord j.1 μ

omit [NeZero n] in
theorem Fixed.mul {A B : Op n} (h : Fixed μ A) (g : Fixed μ B) : Fixed μ (A * B) := by
  intro i j e
  rw [Matrix.mul_apply] at e
  obtain ⟨k,_,hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero e
  obtain ⟨f,u⟩ := mul_ne_zero_iff.mp hk
  exact (h i k f).trans (g k j u)

omit [NeZero n] in
theorem Fixed.transpose {A : Op n} (h : Fixed μ A) : Fixed μ Aᵀ :=
  fun i j e => (h j i e).symm

theorem fixed_contact : Fixed μ (contact (n := n)) := by
  intro i j h
  have e : i.1 = j.1 := by
    by_contra u
    exact h (apart i j u)
  rw [e]

theorem fixed_diffs (U : Config n) {ds : List (Fin 4)} (h : μ ∉ ds) :
    Fixed μ (spinDiffs U ds) := by
  induction ds with
  | nil =>
    intro i j e
    have m : i = j := by
      by_contra d
      exact e (by simp [spinDiffs,Matrix.one_apply,d])
    rw [m]
  | cons ν ds ih =>
    simp only [List.mem_cons,not_or] at h
    refine Fixed.mul (A := wilsonDiff U ν) ?_ (ih h.2)
    intro i j e
    rcases either_step e with u|u <;> rw [u,coord_advance,if_neg h.1]

theorem insert_axis (U : Config n) (k : ℕ) (hk : k < n)
    {A B : Op n} (h : Fixed μ A) (g : Fixed μ B) (i j : Slot n)
    (e : coord i.1 μ = coord j.1 μ) :
    (A * wilsonDiff U μ ^ k * B) i j = returns k 0 0 * (A * B) i j := by
  calc
    _ = (A * (returns k 0 0 • (1 : Op n)) * B) i j := by
      simp only [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases b : B l j = 0
      · rw [b,mul_zero,mul_zero]
      refine congrArg (· * B l j) (Finset.sum_congr rfl fun t _ => ?_)
      by_cases a : A i t = 0
      · rw [a,zero_mul,zero_mul]
      rw [axis_block U μ k hk t l ((h i t a).symm.trans (e.trans (g l j b).symm)),
        Matrix.smul_apply,smul_eq_mul]
    _ = _ := by rw [mul_smul_comm,mul_one,smul_mul_assoc,Matrix.smul_apply,smul_eq_mul]

theorem last_power (U : Config n) (ds : List (Fin 4)) (μ : Fin 4) (m : ℕ) :
    spinDiffs U (ds ++ List.replicate m μ) = spinDiffs U ds * wilsonDiff U μ ^ m := by
  induction ds with
  | nil =>
    simp only [List.nil_append,spinDiffs,List.foldr_nil,one_mul]
    induction m with
    | zero => simp
    | succ m ih => rw [List.replicate_succ,List.foldr_cons,ih,pow_succ']
  | cons ν ds ih =>
    change wilsonDiff U ν * spinDiffs U (ds ++ List.replicate m μ) =
      wilsonDiff U ν * spinDiffs U ds * wilsonDiff U μ ^ m
    rw [ih,mul_assoc]

def block (a b : ℕ) : ℂ := (-1)^b * returns (a+b) 0 0

theorem strip (U : Config n) {ds es : List (Fin 4)} (a b : ℕ) (h : a+b < n)
    (d : μ ∉ ds) (s : μ ∉ es) (i j : Slot n) (e : i.1 = j.1) :
    (spinDiffs U (ds ++ List.replicate a μ) * (contact (n := n)) *
        (spinDiffs U (es ++ List.replicate b μ))ᵀ) i j =
      block a b * (spinDiffs U ds * (contact (n := n)) * (spinDiffs U es)ᵀ) i j := by
  have c : Commute (wilsonDiff U μ) (contact (n := n)) := commute U μ
  have t : ((wilsonDiff U μ ^ b)ᵀ) = (-1 : ℂ)^b • (wilsonDiff U μ ^ b) := by
    rw [Matrix.transpose_pow,diff_transpose,← smul_pow,neg_one_smul]
  rw [last_power,last_power,Matrix.transpose_mul,t,smul_mul_assoc,mul_smul_comm,
    Matrix.smul_apply,smul_eq_mul,mul_assoc (spinDiffs U ds),(c.pow_left a).eq,
    ← mul_assoc,← mul_assoc, mul_assoc (spinDiffs U ds * (contact (n := n))),← pow_add,
    insert_axis U (a+b) h ((fixed_diffs U d).mul fixed_contact) (fixed_diffs U s).transpose
      i j (by rw [e]), block,mul_assoc ((-1 : ℂ)^b)]

end SectorGap.LocalOrder.Blocks

#print axioms SectorGap.LocalOrder.Blocks.fixed_diffs
#print axioms SectorGap.LocalOrder.Blocks.insert_axis
#print axioms SectorGap.LocalOrder.Blocks.last_power
#print axioms SectorGap.LocalOrder.Blocks.strip
