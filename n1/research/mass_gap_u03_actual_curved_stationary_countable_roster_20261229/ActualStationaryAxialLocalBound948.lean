import XuGap.ActualStationaryTreePath948

/-! Exact finite axial correction with original loop derivatives.
The geometry selects the lists before the link-log input. -/
noncomputable section
namespace XuGap.ActualStationaryAxialLocalBound948
open scoped Matrix Matrix.L2OpNorm
open XuGap.NativePTransitions947
open XuGap.ActualMagneticSignedPaths XuGap.ActualMagneticPathTransport
open XuGap.ActualStationaryPathForceJets948 XuGap.ActualStationaryTreePath948
open XuGap.ActualStationaryAxialChain948 XuGap.ActualStationaryAxialEvaluation948

theorem loop_sum_bound (A : LinkLog) (c : List Corner) (M : ℝ)
    (h : ∀ u∈c, ‖loopLinear A u‖≤M) :
    ‖(c.map (loopLinear A)).sum‖≤(c.length:ℝ)*M := by
  induction c with
  | nil=>simp
  | cons u c ih=>
    have h1 := h u (by simp)
    have h2 := ih (fun w hw=>h w (by simp [hw]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    exact (norm_add_le _ _).trans (by linarith)

theorem actual_local_axial {K : Type*} [Fintype K] {x y e : Site}
    (R : PredRow K x y) (p q : List Step) (a : Step)
    (hp : x+displacement stepVector p=e)
    (hq : y+displacement stepVector q=e+stepVector a)
    (N : ℕ) (hr : (route p q a).length≤N) (hR : ∀ k,(R.path k).length≤N) :
    ∀ (A : LinkLog) (M : ℝ), 0≤M →
      (actualLogs A x p).sum=0 → (actualLogs A y q).sum=0 →
      (∀ u : Corner, reachable x u.site N → ‖loopLinear A u‖≤M) →
      ‖signedLog A e a‖≤‖R.read A‖+2*(N:ℝ)^2*M := by
  obtain ⟨c,ha,hl,hs⟩ := tree_pred_roster R p q a hp hq
  intro A M hM ht hu hc
  have hlocal (k:K) : ‖(List.map (loopLinear A) (c k)).sum‖≤2*(N:ℝ)^2*M := by
    have hlen : (c k).length≤2*N^2 := by
      have a := Nat.pow_le_pow_left hr 2
      have b := Nat.pow_le_pow_left (hR k) 2
      have e := hl k
      omega
    have b : ((c k).length:ℝ)≤2*(N:ℝ)^2 := by exact_mod_cast hlen
    exact (loop_sum_bound A (c k) M (fun u hu=>hc u (reachable_mono (hs k u hu) (max_le hr (hR k))))).trans
      (mul_le_mul_of_nonneg_right b hM)
  have hdiff : ‖signedLog A e a-R.read A‖≤2*(N:ℝ)^2*M := by
    rw [ha A ht hu]
    calc
      _ ≤ ∑ k,‖R.weight k • (List.map (loopLinear A) (c k)).sum‖ := norm_sum_le _ _
      _ ≤ ∑ k,R.weight k * (2*(N:ℝ)^2*M) := by
        apply Finset.sum_le_sum
        intro k _
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (R.positive k)]
        exact mul_le_mul_of_nonneg_left (hlocal k) (R.positive k)
      _ = _ := by rw [←Finset.sum_mul,R.norm,one_mul]
  have h := norm_sub_le (signedLog A e a-R.read A) (-R.read A)
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at h
  linarith

end XuGap.ActualStationaryAxialLocalBound948
end
#print axioms XuGap.ActualStationaryAxialLocalBound948.loop_sum_bound
#print axioms XuGap.ActualStationaryAxialLocalBound948.actual_local_axial
