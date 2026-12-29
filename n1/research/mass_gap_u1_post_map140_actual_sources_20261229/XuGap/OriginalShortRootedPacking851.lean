import XuGap.OriginalShortCountablePacking851
namespace XuGap.NativeSchwartz
noncomputable section
open scoped BigOperators
variable {L X:Type*}[Fintype L][DecidableEq X]
/-- Positive unrestricted rooted tree majorant, with exponential
divisor for the unordered children. Actual intersection edges,
not probability of adjacency. Finite cutoff labels only. -/
def originalShortRootTreeMajorant851 (w:L→ℝ)(support:L→Finset X):ℕ→L→ℝ
  | 0=>w
  | h+1=>fun l=>w l*Real.exp (∑ k: L,
      if Disjoint (support l) (support k) then 0 else
      originalShortRootTreeMajorant851 w support h k)
theorem originalShortRootTree_nonneg851
    (w:L→ℝ)(hw:∀ l,0≤w l)(support:L→Finset X)(h:ℕ)(l:L):
    0≤originalShortRootTreeMajorant851 w support h l:=by
  cases h with
  | zero=>exact hw l
  | succ h=>exact mul_nonneg (hw l) (Real.exp_nonneg _)
/-- Original connected cover n consists of n balls, so the number of
candidate intersection sites is ≤b*n, not the volume of its bounding
box. Charge the true actual site hit once per potential child. -/
theorem originalShortRootIntersectionSum851
    (a:L→ℝ)(ha:∀ l,0≤a l)(support:L→Finset X)(B:ℝ)
    (hHit:∀ x,(∑ l:L,if x∈support l then a l else 0)≤B)(l:L):
    (∑ k:L,if Disjoint (support l) (support k) then 0 else a k)≤
      (support l).card*B:=by
  classical
  calc
    _≤∑ k:L,∑ x∈support l,if x∈support k then a k else 0:=by
      apply Finset.sum_le_sum
      intro k _
      by_cases h:Disjoint (support l) (support k)
      · rw [if_pos h]
        exact Finset.sum_nonneg fun x _=>by split_ifs <;> simp [ha]
      · rw [if_neg h]
        have hh:∃ x,x∈support l ∧ x∈support k:=by
          by_contra hn
          apply h
          rw [Finset.disjoint_left]
          exact fun x hx hy=>hn ⟨x,hx,hy⟩
        obtain ⟨x,hx,hy⟩:=hh
        have hs:=Finset.single_le_sum
          (f:=fun x=>if x∈support k then a k else 0)
          (fun y _=>by dsimp;split_ifs <;> simp [ha]) hx
        simpa only [if_pos hy] using hs
    _=∑ x∈support l,∑ k:L,if x∈support k then a k else 0:=Finset.sum_comm
    _≤∑ _x∈support l,B:=Finset.sum_le_sum fun x _=>hHit x
    _=_:=by simp [nsmul_eq_mul]
/-- A single original spare exponential cover buys the complete
unrestricted rooted child sum. This is the quantitative actual
local linked-envelope receiver; all depth cutoffs obey the same
bound, including the original full seed/optional label roster.
Unlike bounding a product of independent local normalized factors,
it uses only true actual support intersection. -/
theorem originalShortRootTreeBound851
    (w:L→ℝ)(hw:∀ l,0≤w l)(support:L→Finset X)(n:L→ℝ)
    (hn:∀ l,0≤n l)(b a B:ℝ)(ha:0≤a)(hB:0≤B)
    (hCover:∀ l,(support l).card≤b*n l)(hSmall:b*B≤a)
    (hHit:∀ x,(∑ l:L,if x∈support l then w l*Real.exp (a*n l) else 0)≤B):
    ∀ h,∀ l,originalShortRootTreeMajorant851 w support h l≤w l*Real.exp (a*n l):=by
  intro h
  induction h with
  | zero=>
    intro l
    change w l≤w l*Real.exp (a*n l)
    have he:1≤Real.exp (a*n l):=by simpa using Real.exp_le_exp.mpr (mul_nonneg ha (hn l))
    simpa only [mul_one] using mul_le_mul_of_nonneg_left he (hw l)
  | succ h ih=>
    intro l
    have hHit':∀ x,(∑ k:L,if x∈support k then originalShortRootTreeMajorant851 w support h k else 0)≤B:=by
      intro x
      apply le_trans _ (hHit x)
      apply Finset.sum_le_sum
      intro k _
      split_ifs
      · exact ih k
      · rfl
    have hh:=originalShortRootIntersectionSum851
      (originalShortRootTreeMajorant851 w support h)
      (originalShortRootTree_nonneg851 w hw support h) support B hHit' l
    have hh':(support l).card*B≤a*n l:=by
      calc
        _≤(b*n l)*B:=mul_le_mul_of_nonneg_right (hCover l) hB
        _=(b*B)*n l:=by ring
        _≤_:=mul_le_mul_of_nonneg_right hSmall (hn l)
    change w l*Real.exp _≤w l*Real.exp (a*n l)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hh.trans hh')) (hw l)
#print axioms originalShortRootTree_nonneg851
#print axioms originalShortRootIntersectionSum851
#print axioms originalShortRootTreeBound851
end
end XuGap.NativeSchwartz
