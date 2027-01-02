import WindowJets.Inner

/-! At order K the rate is KD and the price is the restriction of one full matrix. No determinant size, window cardinality or number of centers enters. -/
namespace XuGap.WindowJets
noncomputable section
open scoped BigOperators

open WickJets Matrix
open scoped ContDiff
open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {u : E} {t D B P Q : ℝ} {f g : E → ℝ}

variable {G I : Type} [Fintype G] [Fintype I] (e : I ↪ G)
    {A R S : Matrix G G ℝ}

variable [DecidableEq I] (M : E → Matrix I I ℝ)
  (pos : ∀ w, (M w).PosDef) (ht : 0 ≤ t) (lt : t ≤ 1) (hd : 0 ≤ D)
  (ha : ∀ i j, 0 ≤ A i j) (hr : ∀ i j, 0 ≤ R i j)
  (m : ∀ i j, marked K u t D (A (e i) (e j)) (fun w => M w i j))
  (r : ∀ i j, ‖(M u)⁻¹ i j‖ ≤ R (e i) (e j))

include pos ht lt hd ha hr m r in
theorem inverse (i j : I) :
    marked K u t (K*D) (envelope R A K (e i) (e j))
      (fun w => (M w)⁻¹ i j) := by
  induction K generalizing i j with
  | zero =>
    exact base (smooth_inverse e M pos hd ha hr m r i j) (r i j)
  | succ k ih =>
    have f (l) := (ih (fun a b => (m a b).mono) l j).plain
    have b := env_nn hr ha k
    have h (l) := inner e M ht hd ha b l j (m l) f
      (fun n => smooth_inverse e M pos hd ha hr m r n j)
      (by positivity)
    have d : 0 ≤ D + k*D := by positivity
    have q := outer e M ht d (mul_nn ha b) hr i j (r i) h
    have a := affine _ (r i j) q ht lt d (mul_nn hr (mul_nn ha b) _ _)
    rw [show (fun w => (M w)⁻¹ i j) =
        fun w => (M u)⁻¹ i j + ((M u)⁻¹ * ((M u-M w)*(M w)⁻¹)) i j from
      funext fun w => congrArg (fun N : Matrix I I ℝ => N i j) (resolvent M pos (u := u) w),
      envelope,Matrix.add_apply,Nat.cast_succ,add_mul,one_mul,add_comm _ D]
    exact a

end
end XuGap.WindowJets
#print axioms XuGap.WindowJets.inverse
