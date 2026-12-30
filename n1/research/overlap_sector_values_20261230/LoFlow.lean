import LoGermClaim

/-!
# The real boost subgroup and its action from a neighborhood of zero
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory LorentzCorner
namespace LorentzGerm
variable {T : Theory}

theorem boost_add (s t : ℝ) : boost (s+t) = boost s * boost t := by
  apply Subtype.ext
  change (boost (s+t)).1 = (boost s).1 * (boost t).1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [boost,Matrix.mul_apply,Fin.sum_univ_two,add_div,Real.exp_add,neg_add,mul_comm]

theorem boost_axis : boost (2 * Real.log 2) = axis := by
  apply Subtype.ext
  change (boost (2 * Real.log 2)).1 = axis.1
  norm_num [boost,axis,show 2 * Real.log 2 / 2 = Real.log 2 by ring, Real.exp_neg,Real.exp_log]

theorem near {x : T.H} {δ : ℝ} (h : 0 < δ)
    (k : ∀ t : ℝ, |t| < δ → T.U.lor (boost t) x = x) (t : ℝ) :
    T.U.lor (boost t) x = x := by
  obtain ⟨n,p⟩ := exists_nat_gt (|t|/δ)
  have nn : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity) p
  have b : |t/(n:ℝ)| < δ := by
    rw [abs_div,abs_of_pos nn,div_lt_iff₀ nn,mul_comm]
    exact (div_lt_iff₀ h).mp p
  have rep (m : ℕ) : T.U.lor (boost ((m:ℝ)*(t/n))) x = x := by
    induction m with
    | zero => simpa only [Nat.cast_zero,zero_mul] using k 0 (by simpa using h)
    | succ m ih =>
      rw [Nat.cast_succ,add_mul,one_mul,boost_add,map_mul]
      change T.U.lor (boost ((m:ℝ)*(t/n))) (T.U.lor (boost (t/n)) x) = x
      rw [k _ b,ih]
  simpa only [mul_div_cancel₀ _ nn.ne'] using rep n

#print axioms LorentzGerm.boost_add
#print axioms LorentzGerm.boost_axis
#print axioms LorentzGerm.near
end LorentzGerm
