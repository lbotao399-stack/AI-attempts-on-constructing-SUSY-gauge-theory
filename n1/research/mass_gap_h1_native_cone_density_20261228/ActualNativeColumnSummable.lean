import XuGap.ActualFiniteBandUltralimitNativeWindow
import Mathlib.Topology.Algebra.InfiniteSum.Order
set_option maxHeartbeats 1000000
noncomputable section
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ i, 0≤e i)
variable (B : NativeCutBlocks S e)

theorem actualNativeColumn_of_summableWindows (a : ℕ → ℝ) (ha : ∀ j, 0≤a j)
    (hsum : Summable a) (C : ℝ) (hC : 0≤C)
    (hW : ∀ j i, ‖nativeWindowData S e B j 0 i‖≤C*a j) :
    ∀ l i, ‖B.data l 2 i‖≤C*(∑' j, a j) := by
  have hbase (i : ℕ) : ‖B.data 2 2 i‖≤C*a 0 := by
    simpa [nativeWindowData] using hW 0 i
  have h (l i : ℕ) : ‖B.data l 2 i‖≤C*(∑ j ∈ Finset.range (max 1 (l-1)), a j) := by
    induction l using Nat.strong_induction_on with
    | h l ih =>
      by_cases hl : l≤2
      · have heq := B.left_nest hl 2 i
        rw [← heq]
        have hp : ‖S.cut (e i*l)‖ ≤ 1 := (S.cut_band _).contraction
        have hcount : max 1 (l-1)=1 := by omega
        rw [hcount,Finset.sum_range_one]
        calc
          ‖S.cut (e i*l) * B.data 2 2 i‖ ≤ ‖S.cut (e i*l)‖ * ‖B.data 2 2 i‖ := ContinuousLinearMap.opNorm_comp_le (S.cut (e i*l)) (B.data 2 2 i)
          _ ≤ ‖B.data 2 2 i‖ := mul_le_of_le_one_left (ContinuousLinearMap.opNorm_nonneg _) hp
          _ ≤ _ := hbase i
      · let j := l-2
        have hj : 0<j := by dsimp [j]; omega
        have hj0 : j≠0 := hj.ne'
        have hlj : j+2=l := by dsimp [j]; omega
        have hWj := hW j i
        simp only [nativeWindowData,hj0,if_false,if_true,or_true,sub_zero,add_zero,hlj] at hWj
        have hjl : j<l := by dsimp [j]; omega
        have hcount : max 1 (l-1)=j+1 := by dsimp [j]; omega
        have hjcount : max 1 (j-1)≤j := by omega
        have hsum' : (∑ k ∈ Finset.range (max 1 (j-1)), a k) ≤ ∑ k ∈ Finset.range j, a k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hjcount) (fun k _ _ => ha k)
        rw [hcount,Finset.sum_range_succ,mul_add]
        calc
          ‖B.data l 2 i‖ = ‖(B.data l 2 i-B.data j 2 i)+B.data j 2 i‖ := by rw [sub_add_cancel]
          _ ≤ ‖B.data l 2 i-B.data j 2 i‖+‖B.data j 2 i‖ := norm_add_le _ _
          _ ≤ C*a j+C*(∑ k ∈ Finset.range j,a k) :=
            add_le_add hWj ((ih j hjl).trans (mul_le_mul_of_nonneg_left hsum' hC))
          _ = _ := add_comm _ _
  intro l i
  exact (h l i).trans (mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ (fun j _ => ha j)) hC)

#print axioms XuGap.ActualUltraPreHilbert.actualNativeColumn_of_summableWindows
end ActualUltraPreHilbert
end XuGap
