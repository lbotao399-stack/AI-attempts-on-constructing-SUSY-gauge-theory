import ChargeLimit.MinorFrame

/-! Triangularize any finite insertion sequence, padding or truncating
to construct the basis. Dimension overflow and dependence are allowed. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Minor
open Contact
variable {N : ℕ+}
open scoped Matrix.Norms.L2Operator InnerProductSpace
open InnerProductSpace

def basis (v : ℕ → Vector N) : Frame N :=
  gramSchmidtOrthonormalBasis (by rw [finrank_euclideanSpace,Fintype.card_fin])
    (fun i : Axis N => v i.val)

lemma triangular (v : ℕ → Vector N) (k : ℕ) (i : Axis N) (hk : k < i.val) :
    (basis v).repr (v k) i = 0 :=
  gramSchmidtOrthonormalBasis_inv_triangular' _ (fun j : Axis N => v j.val)
    (i:=⟨k,hk.trans i.isLt⟩) (j:=i) hk

lemma coord_norm (b : Frame N) (x : Vector N) (i : Axis N) :
    ‖b.repr x i‖ ≤ ‖x‖ :=
  (PiLp.norm_apply_le _ _).trans_eq (b.repr.norm_map x)

def blade (b : Frame N) (l : List (Component N)) := Paper.subst (unit b) (word l)

def covers (N : ℕ+) (k : ℕ) (l : List (Component N)) : Prop :=
  ∀ i : Axis N, i.val < k → index N i ∈ l

lemma blade_zero (b : Frame N) (l : List (Component N)) (p : Component N) (hp : p ∈ l) :
    blade b l * Paper.subst (unit b) (gen p) = 0 := by
  rw [blade,← map_mul,word_kill hp,map_zero]

theorem advance (v : ℕ → Vector N) (k : ℕ) (l : List (Component N))
    (hl : covers N k l) :
    ∃ (t : List (Component N)) (z : ℂ), covers N (k+1) t ∧ t.length ≤ l.length + 1 ∧ ‖z‖ ≤ ‖v k‖ ∧
      blade (basis v) l * field N (v k) = z • blade (basis v) t := by
  by_cases h : k < Fintype.card (Component N)
  · let i : Axis N := ⟨k,h⟩
    refine ⟨l ++ [index N i],(basis v).repr (v k) i,?_,by simp,coord_norm _ _ _,?_⟩
    · intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with he | he
      · exact List.mem_append_left _ (hl j he)
      have : j = i := Fin.ext he
      simp [this]
    rw [expansion (basis v),Finset.mul_sum,Finset.sum_eq_single i]
    · rw [mul_smul_comm,blade,blade,word_append,word_single,map_mul]
    · intro j _ hji
      rcases lt_or_gt_of_ne hji with hj | hj
      · rw [mul_smul_comm,blade_zero _ _ _ (hl j hj),smul_zero]
      rw [triangular v k j hj,zero_smul,mul_zero]
    exact fun he => (he (Finset.mem_univ i)).elim
  refine ⟨l,0,fun j _ => hl j (lt_of_lt_of_le j.isLt (not_lt.mp h)),Nat.le_succ _,by simp,?_⟩
  rw [zero_smul,expansion (basis v),Finset.mul_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hj := hl j (lt_of_lt_of_le j.isLt (not_lt.mp h))
  rw [mul_smul_comm,blade_zero _ _ _ hj,smul_zero]

end ChargeLimit.Minor
