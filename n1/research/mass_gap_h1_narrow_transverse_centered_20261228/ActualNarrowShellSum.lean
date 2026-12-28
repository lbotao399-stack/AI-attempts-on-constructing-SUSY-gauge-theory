import XuGap.CenterSum
noncomputable section
open Filter Topology BigOperators
namespace XuGap
def actualNarrowShellCost (δ t:ℝ):ℝ:=min δ t / Real.sqrt t

theorem actualNarrowShellCost_nonneg {δ t:ℝ} (hd:0≤δ) (ht:0<t):
    0≤actualNarrowShellCost δ t:=by unfold actualNarrowShellCost;positivity

theorem actualShrinking_sqrt (e:ℝ) (he:0<e) (n:ℕ):
    Real.sqrt (shrinkingTransfer e n)=Real.sqrt e*((1:ℝ)/2)^n:=by
  unfold shrinkingTransfer
  rw [Real.sqrt_mul he.le]
  congr 1
  induction n with
  | zero=>simp
  | succ n ih=>rw [pow_succ,Real.sqrt_mul (by positivity),ih,show Real.sqrt (1/4:ℝ)=1/2 by rw [show (1/4:ℝ)=(1/2:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)],pow_succ]
theorem actualHalfGeom_sum (n:ℕ):
    (∑ j∈Finset.range n,((1:ℝ)/2)^j)≤2:=by
  have h (n:ℕ):(∑ j∈Finset.range n,((1:ℝ)/2)^j)=2-2*((1:ℝ)/2)^n:=by
    induction n with
    | zero=>simp
    | succ n ih =>rw [Finset.sum_range_succ,ih,pow_succ];ring_nf
  rw [h n]
  exact sub_le_self _ (by positivity)

theorem actualNarrowShellCost_low {δ e:ℝ} (_hd:0<δ) (he:0<e) (n0 j:ℕ)
    (h:shrinkingTransfer e n0≤δ):
    actualNarrowShellCost δ (shrinkingTransfer e (n0+j))≤Real.sqrt δ*((1:ℝ)/2)^j:=by
  let t:=shrinkingTransfer e (n0+j)
  have ht:0<t:=shrinkingTransfer_pos he _
  have hn:Real.sqrt t=Real.sqrt (shrinkingTransfer e n0)*((1:ℝ)/2)^j:=by
    unfold t
    rw [actualShrinking_sqrt e he,actualShrinking_sqrt e he,pow_add,mul_assoc]
  calc
    _ ≤ t/Real.sqrt t:=div_le_div_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)
    _ = Real.sqrt t:=by
      apply (div_eq_iff (Real.sqrt_pos.2 ht).ne').2
      exact (Real.mul_self_sqrt ht.le).symm
    _ ≤ _ :=by rw [hn];exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h) (by positivity)

theorem actualNarrowShellCost_high {δ e:ℝ} (hd:0<δ) (he:0<e) (n0 j:ℕ)
    (hj:j<n0) (h:δ≤shrinkingTransfer e (n0-1)):
    actualNarrowShellCost δ (shrinkingTransfer e j)≤Real.sqrt δ*((1:ℝ)/2)^(n0-1-j):=by
  let t:=shrinkingTransfer e j
  let k:=n0-1-j
  have hk:j+k=n0-1:=by unfold k;omega
  have ht:0<t:=shrinkingTransfer_pos he _
  have hn:Real.sqrt (shrinkingTransfer e (n0-1))=Real.sqrt t*((1:ℝ)/2)^k:=by
    rw [←hk,actualShrinking_sqrt e he]
    unfold t
    rw [actualShrinking_sqrt e he,pow_add,mul_assoc]
  have hroot:=Real.sqrt_le_sqrt h
  rw [hn] at hroot
  calc
    _ ≤ δ/Real.sqrt t:=div_le_div_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)
    _ ≤ _ :=by
      apply (div_le_iff₀ (Real.sqrt_pos.2 ht)).2
      change δ≤Real.sqrt δ*((1:ℝ)/2)^k*Real.sqrt t
      calc
        δ = Real.sqrt δ*Real.sqrt δ := (Real.mul_self_sqrt hd.le).symm
        _ ≤ Real.sqrt δ*(Real.sqrt t*((1:ℝ)/2)^k):=mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg _)
        _ = _ :=by ring_nf

theorem actualNarrowShellCost_uniform {δ e:ℝ} (hd:0<δ) (he:0<e) (N:ℕ):
    (∑ j∈Finset.range N,actualNarrowShellCost δ (shrinkingTransfer e j))≤4*Real.sqrt δ:=by
  have hex:∃ n:ℕ,shrinkingTransfer e n≤δ:=by
    have ht:∀ᶠ n in atTop,shrinkingTransfer e n<δ:=(shrinkingTransfer_limit e).eventually (gt_mem_nhds hd)
    obtain ⟨n,hn⟩:=ht.exists
    exact ⟨n,hn.le⟩
  let n0:=Nat.find hex
  have h0:shrinkingTransfer e n0≤δ:=Nat.find_spec hex
  have hHigh (n:ℕ)(hn:n≤n0):
      (∑ j∈Finset.range n,actualNarrowShellCost δ (shrinkingTransfer e j))≤2*Real.sqrt δ:=by
    by_cases hz:n0=0
    · have hN:n=0:=by omega
      simp [hN]
    have hprev:δ≤shrinkingTransfer e (n0-1):=le_of_not_ge (by
      intro hh
      have hp:=Nat.find_min' hex hh
      change n0≤n0-1 at hp
      omega)
    have hs:(∑ j∈Finset.range n,actualNarrowShellCost δ (shrinkingTransfer e j))≤
      ∑ j∈Finset.range n0,actualNarrowShellCost δ (shrinkingTransfer e j):=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) (fun j _ _=>actualNarrowShellCost_nonneg hd.le (shrinkingTransfer_pos he _))
    refine hs.trans ?_
    refine (Finset.sum_le_sum fun j hj=>actualNarrowShellCost_high hd he n0 j (Finset.mem_range.mp hj) hprev).trans ?_
    rw [←Finset.mul_sum]
    obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero hz
    rw [hk,Nat.succ_sub_one,Finset.sum_flip]
    have hq:=actualHalfGeom_sum (k+1)
    exact (mul_le_mul_of_nonneg_left hq (Real.sqrt_nonneg _)).trans_eq (by ring_nf)
  by_cases hN:N≤n0
  · exact (hHigh N hN).trans (by linarith [Real.sqrt_nonneg δ])
  let k:=N-n0
  have hk:n0+k=N:=by unfold k;omega
  rw [←hk,Finset.sum_range_add]
  have hl:(∑ i∈Finset.range k,actualNarrowShellCost δ (shrinkingTransfer e (n0+i)))≤2*Real.sqrt δ:=by
    refine (Finset.sum_le_sum fun j _=>actualNarrowShellCost_low hd he n0 j h0).trans ?_
    rw [←Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (actualHalfGeom_sum k) (Real.sqrt_nonneg _)).trans_eq (by ring_nf)
  exact (add_le_add (hHigh n0 le_rfl) hl).trans_eq (by ring_nf)

#print axioms XuGap.actualNarrowShellCost_nonneg
#print axioms XuGap.actualShrinking_sqrt
#print axioms XuGap.actualHalfGeom_sum
#print axioms XuGap.actualNarrowShellCost_low
#print axioms XuGap.actualNarrowShellCost_high
#print axioms XuGap.actualNarrowShellCost_uniform
end XuGap
