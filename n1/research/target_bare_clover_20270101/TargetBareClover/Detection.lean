import TargetBareClover.Separation

/-! The six second moments at a single site recover both copies of the oriented strength coefficients and the difference of the bilinear coefficients. -/

namespace TargetBareClover
open TargetReconstruction Paper
open TargetReconstruction.BareTurned
noncomputable section

open Filter TargetLabelMotion
open scoped Topology
variable {n : ℕ+} (hn : 2 ≤ n.val) (x : Lattice n) (β : ℝ) {c : SU2 → ℝ}
  (hc : IsCutoff c) {u v : Field → ℂ}

theorem same_scalar (b : Bool) (h : ∀ᶠ U in 𝓝 (trivialField (n*2)),
    chiral b (back x (joint x U u v)) = 0) :
    u (.bilinear b) = v (.bilinear b) := by
  have e := h.self_of_nhds
  rw [chiral_joint] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (by cases b <;> norm_num))

include hn

theorem no_strength {i j : Fin 4} (ij : i < j) (α : Fin 4)
    (e : ∀ᶠ U in 𝓝 (trivialField (n*2)), first α 2 (back x (joint x U u v)) = 0) :
    u (.strength i j α) = u (.strength j i α) ∧
    v (.strength i j α) = v (.strength j i α) := by
  obtain ⟨t,ht,hs,hp⟩ := (small_circle.and (((lower_moves x i j).eventually e).and
    ((moves x i j).eventually e))).exists
  have a := first_joint x (lower x i j (circle t)) u v ij α 0 (signal 2 (circle t) / 4)
    (fun k l kl => by rw [lower_loop hn,south_signal ij kl]; simp)
    (fun k l kl => by simp only [clover,lower_loop hn,south_signal ij kl]; simp [ite_div])
  have b := first_joint x (finePulse x i j (circle t)) u v ij α
    (signal 2 (circle t)) (signal 2 (circle t) / 4)
    (fun k l kl => by rw [local_loop hn,pulse_signal ij kl]; simp)
    (fun k l kl => by rw [local_clover hn,pulse_clover ij kl])
  rw [a,mul_zero,zero_sub,neg_eq_zero] at hs
  rw [b,hs,sub_zero] at hp
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right ht),
    sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_right (div_ne_zero ht (by norm_num)))⟩

def matching (u v : Field → ℂ) : Prop :=
  (∀ b, u (.bilinear b) = v (.bilinear b)) ∧
  ∀ i j : Fin 4, i < j → ∀ α, u (.strength i j α) = u (.strength j i α) ∧
    v (.strength i j α) = v (.strength j i α)

def six (c : SU2 → ℝ) (u v : Field → ℂ) : Prop :=
  (∀ b, moment x β c u v (chiral b) = 0) ∧
  ∀ α, moment x β c u v (first α 2) = 0

include hc in
theorem recover_rows (h : six x β c u v) : matching u v :=
  ⟨fun b => same_scalar x b (moment_zero x β hc _ (h.1 b)),
    fun _ _ e α => no_strength hn x e α (moment_zero x β hc _ (h.2 α))⟩

omit hn in
theorem joint_exact (h : matching u v) (U : GaugeField (n*2)) : joint x U u v = 0 := by
  rw [joint_basis]
  apply Finset.sum_eq_zero
  rintro ⟨b | ⟨i,j,α⟩,hl⟩ _
  · simp only [reduce,centered,exact_bilinear,h.1 b,sub_self]
  · obtain ⟨e,d⟩ := h.2 i j hl α
    simp only [reduce,e,d,sub_self,zero_smul]

include hc in
theorem six_iff : six x β c u v ↔ matching u v := by
  refine ⟨recover_rows hn x β hc,fun h => ?_⟩
  exact ⟨fun b => vanish x β hc (joint_exact x h) _,fun α => vanish x β hc (joint_exact x h) _⟩

theorem exact_iff : (∀ U, joint x U u v = 0) ↔ matching u v := by
  refine ⟨fun h => ⟨fun b => same_scalar x b ?_,fun _ _ e α => no_strength hn x e α ?_⟩,
    joint_exact x⟩
  all_goals exact Eventually.of_forall fun U => by rw [h,map_zero,map_zero]

end
end TargetBareClover

#print axioms TargetBareClover.same_scalar
#print axioms TargetBareClover.no_strength
#print axioms TargetBareClover.matching
#print axioms TargetBareClover.six
#print axioms TargetBareClover.recover_rows
#print axioms TargetBareClover.joint_exact
#print axioms TargetBareClover.six_iff
#print axioms TargetBareClover.exact_iff
