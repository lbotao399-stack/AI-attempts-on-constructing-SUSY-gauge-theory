import TargetReconstruction.Periodic.WordNSpin

namespace TargetReconstruction.Periodic
open Matrix Complex MeasureTheory Filter Paper TargetReconstruction
open scoped Topology ContDiff SchwartzMap ComplexConjugate
noncomputable section
namespace WordN


theorem quat_neg (x : Space) : quaternion (-x) = -quaternion x := by
  simp [quaternion, Fin.sum_univ_three]; abel

theorem quat_single (j : Fin 4) : quaternion (EuclideanSpace.single j 1) = (q j).val := by
  have h : T j (EuclideanSpace.single 3 1) = EuclideanSpace.single j 1 := by
    ext k
    fin_cases j <;> fin_cases k <;> simp [T_apply, negC, P]
  rw [← h, (basis _).turn]
  simp [quaternion, Fin.sum_univ_three, PiLp.single_apply]

theorem q_mul (i j : Fin 4) : ∃ k, q i * q j = q k ∨ q i * q j = -(q k) := by
  let k := P i j
  have h : T i (EuclideanSpace.single j 1) =
      if negC i k then -(EuclideanSpace.single k 1) else EuclideanSpace.single k 1 := by
    ext l
    by_cases hl : l = k
    · subst l; rw [T_apply]; simp [k]; split <;> simp
    have hn : (P i).symm l ≠ j := fun e => hl ((Equiv.symm_apply_eq _).mp e)
    rw [T_apply]; split_ifs <;> simp [hn, hl]
  have ht := (basis i).turn (EuclideanSpace.single j 1)
  rw [h, quat_single] at ht
  refine ⟨k, ?_⟩
  split at ht
  · right
    apply Subtype.ext
    simpa [quat_neg, quat_single] using ht.symm
  · left
    apply Subtype.ext
    simpa [quat_single] using ht.symm

/-- The eight signed basis elements. -/
def Q := {A : SL2 // ∃ k, A = q k ∨ A = -(q k)}

instance : Finite Q := by
  let f : Fin 4 × Bool → Q := fun (k,b) => ⟨if b then q k else -q k, k, by split <;> simp⟩
  apply Finite.of_surjective f
  rintro ⟨A,k,rfl|rfl⟩
  · exact ⟨(k,true),rfl⟩
  · exact ⟨(k,false),rfl⟩

instance : Fintype Q := Fintype.ofFinite _

def unitQ : Q := ⟨1, 3, Or.inl rfl⟩
def minusQ : Q := ⟨-1, 3, Or.inr rfl⟩

def times (μ : Fin 4) (A : Q) : Q :=
  ⟨q μ * A.val, by
    obtain ⟨j,h|h⟩ := A.property
    · rw [h]; exact q_mul _ _
    rw [h, mul_neg]
    obtain ⟨k,h|h⟩ := q_mul μ j
    · exact ⟨k,Or.inr (congrArg Neg.neg h)⟩
    · exact ⟨k,Or.inl (by rw [h, neg_neg])⟩⟩

def leftQ (μ : Fin 4) : Equiv.Perm Q :=
  Equiv.ofBijective (times μ) (Finite.injective_iff_bijective.mp fun _ _ h =>
    Subtype.ext (mul_left_cancel (congrArg Subtype.val h)))

theorem left_val (μ : Fin 4) (A : Q) : (leftQ μ A).val = q μ * A.val := rfl

theorem right_val (μ : Fin 4) (A : Q) : ((leftQ μ).symm A).val = (q μ)⁻¹ * A.val := by
  apply (eq_inv_mul_iff_mul_eq).2
  rw [← left_val, Equiv.apply_symm_apply]

theorem liftQ (A : Q) : ∃ R, Lift A.val 1 R := by
  rcases A.property with ⟨k,h|h⟩ <;> rw [h]
  · exact ⟨_, basis k⟩
  refine ⟨(T k).trans (.neg ℝ), ?_, (basis k).right, (basis k).signed.trans ?_, ?_⟩
  · change -(q k).val ∈ _
    rw [Matrix.mem_unitaryGroup_iff, star_neg, neg_mul_neg]
    exact Matrix.mem_unitaryGroup_iff.mp (basis k).left
  · exact fun j => ⟨j, fun x => abs_neg _⟩
  · intro x
    change quaternion (-(T k x)) = -(q k).val * _ * _
    rw [quat_neg, (basis k).turn, neg_mul, neg_mul]

theorem liftPair (A B : Q) : ∃ R, Lift A.val (bar B.val) R := by
  obtain ⟨_,h⟩ := liftQ A
  obtain ⟨_,g⟩ := liftQ B
  have := h.mul g.other
  rw [one_mul, mul_one] at this
  exact ⟨_,this⟩

theorem bar_minus : bar (-1) = -1 := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  change conj (-(1 : Matrix _ _ ℂ) i j) = -(1 : Matrix _ _ ℂ) i j
  simp [Matrix.one_apply]

end WordN
end
end TargetReconstruction.Periodic
