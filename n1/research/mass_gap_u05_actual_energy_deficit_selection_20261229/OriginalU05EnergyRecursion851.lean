import XuGap.OriginalU05EnergyNegativeTail851
import Mathlib.Analysis.SpecificLimits.Basic

/-! Fixed original period stride k' and multiplicative L^{-4K}.
 No retuning or varying stride is needed to close the recursion. -/
noncomputable section
open Filter Topology
namespace XuGap.NativeSchwartz
variable (U E:ℕ→ℝ) (k:ℕ) (hk:0<k)
 {ρ C:ℝ} (hρ:0≤ρ) (hρ':ρ<1)
 (hU:∀ n,0≤U n)
 (hRec:∀ n,U (n+k)≤ρ*(U n+C*E n))
 (hE:Tendsto E atTop (𝓝 0))

include hk hρ hρ' hU hRec hE in
theorem originalU05Energy_recursion_tendsto851:
    Tendsto U atTop (𝓝 0):=by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ:0<(1-ρ)*(ε/2):=mul_pos (sub_pos.mpr hρ') (half_pos hε)
  have ht:Tendsto (fun n=>ρ*C*E n) atTop (𝓝 0):=by
    simpa using hE.const_mul (ρ*C)
  obtain ⟨N,hN⟩:=eventually_atTop.1 (ht.eventually (eventually_lt_nhds hδ))
  let B:ℝ:=∑ r∈Finset.range k,U (N+r)
  have hB:0≤B:=by unfold B;exact Finset.sum_nonneg fun _ _=>hU _
  have hbr (r:ℕ) (hr:r<k):U (N+r)≤B:=by
    unfold B
    exact Finset.single_le_sum (f:=fun r:ℕ=>U (N+r)) (fun i _=>hU _) (Finset.mem_range.mpr hr)
  have hbound (r:ℕ) (hr:r<k) (m:ℕ):U (N+r+m*k)≤ρ^m*B+ε/2:=by
    induction m with
    | zero => simp only [zero_mul,add_zero,pow_zero,one_mul]; exact (hbr r hr).trans (le_add_of_nonneg_right (half_pos hε).le)
    | succ m ih =>
      have hi:=hRec (N+r+m*k)
      rw [show N+r+m*k+k=N+r+(m+1)*k by rw [Nat.add_mul,one_mul];omega] at hi
      have hsmall:(ρ*C)*E (N+r+m*k)≤(1-ρ)*(ε/2):=(hN _ (by omega)).le
      refine hi.trans ?_
      rw [pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left ih hρ]
  have hp:Tendsto (fun m:ℕ=>ρ^m*B) atTop (𝓝 0):=by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ hρ').mul_const B
  obtain ⟨m,hm⟩ : ∃ m:ℕ,ρ^m*B<ε/2:=(hp.eventually (eventually_lt_nhds (half_pos hε))).exists
  filter_upwards [eventually_ge_atTop (N+m*k)] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (hU n)]
  let r:ℕ:=(n-N)%k
  let j:ℕ:=(n-N)/k
  have hr:r<k:=Nat.mod_lt _ hk
  have hj:m≤j:=by
    apply (Nat.le_div_iff_mul_le hk).2
    omega
  have heq:n=N+r+j*k:=by
    unfold r j
    have h:=Nat.mod_add_div (n-N) k
    rw [mul_comm k] at h
    omega
  have hb:=hbound r hr j
  rw [←heq] at hb
  have hpow:ρ^j*B≤ρ^m*B:=mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hρ hρ'.le hj) hB
  linarith

#print axioms XuGap.NativeSchwartz.originalU05Energy_recursion_tendsto851
end XuGap.NativeSchwartz
