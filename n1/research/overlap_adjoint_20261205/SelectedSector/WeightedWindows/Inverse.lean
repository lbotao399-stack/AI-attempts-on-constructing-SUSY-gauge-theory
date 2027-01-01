import WeightedWindows.Difference

/-! The global finite sum of rates is used only to obtain smoothness. Each quantitative estimate uses the two adjacent edge weights and a single ambient matrix envelope. -/
namespace XuGap.WeightedWindows
noncomputable section
open scoped BigOperators

open WindowJets WickJets Matrix
open scoped ContDiff
open Filter Topology

variable {G I : Type} {τ : G → ℝ} {Z A R L : Matrix G G ℝ}
    {K N : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E} {t D B P Q : ℝ} {f g : E → ℝ}
variable [Fintype G] [Fintype I] [DecidableEq I] (e : I ↪ G) (M : E → Matrix I I ℝ)
    (s : Travel N τ Z) (ht : 0 ≤ t) (lt : t ≤ 1) (hd : 0 ≤ D)
    (ha : ∀ i j, 0 ≤ A i j) (hr : ∀ i j, 0 ≤ R i j)
    (pos : ∀ w, (M w).PosDef)
    (m : ∀ i j, marked K u t (D*τ (e i)) (A (e i) (e j)) (fun w => M w i j))
    (r : ∀ i j, ‖(M u)⁻¹ i j‖ ≤ R (e i) (e j))

omit [Fintype G] in
include s ht hd ha hr pos m r in
theorem regular (i j : I) :
    ContDiff ℝ K (fun w => (M w)⁻¹ i j) := by
  have b (i : I) := mul_nonneg hd (s.nn (e i))
  have h (i : I) : D*τ (e i) ≤ ∑ j, D*τ (e j) :=
    Finset.single_le_sum (f := fun j => D*τ (e j)) (fun j _ => b j) (Finset.mem_univ _)
  exact smooth_inverse e M pos (Finset.sum_nonneg fun i _ => b i) ha hr
    (fun l k => (m l k).expand ht (b _) (h l) le_rfl) r i j

include s ht lt hd ha hr pos m r in
theorem inverse (limit : K ≤ N) (i j : I) :
    marked K u t (K*D*τ (e i)) (envelope (pay Z R) (pay Z A) K (e i) (e j))
      (fun w => (M w)⁻¹ i j) := by
  have hR := s.paid hr
  have hA := s.paid ha
  have bound (i j) := (r i j).trans (s.enlarge hr _ _)
  induction K generalizing i j with
  | zero =>
    exact base (regular e M s ht hd ha hr pos m r i j) (bound i j)
  | succ k ih =>
    have lk : k ≤ N := Nat.le_trans (Nat.le_succ _) limit
    have f (l) := (ih (fun a b => (m a b).mono) lk l j).plain
    have b := env_nn hR hA k
    have h (l) := difference e M s ht hd ha b l j lk (m l) f
      (fun n => regular e M s ht hd ha hr pos m r n j) (by positivity)
    have d : 0 ≤ D + k*D := by positivity
    have q := outside e M s ht d (mul_nn hA b) hr i j limit (r i) h
    have a := affine _ (bound i j) q ht lt (mul_nonneg d (s.nn _))
      (mul_nn hR (mul_nn hA b) _ _)
    rw [show (fun w => (M w)⁻¹ i j) =
        fun w => (M u)⁻¹ i j + ((M u)⁻¹ * ((M u-M w)*(M w)⁻¹)) i j from
      funext fun w => congrArg (fun Y : Matrix I I ℝ => Y i j) (resolvent M pos (u := u) w),
      envelope,Matrix.add_apply,Nat.cast_succ,add_mul,one_mul,add_comm _ D]
    exact a

end
end XuGap.WeightedWindows
#print axioms XuGap.WeightedWindows.regular
#print axioms XuGap.WeightedWindows.inverse
