import SectorGap.SingletDetector
import SectorGap.QuarticUnits

/-! # A gauge-invariant counterexample to scalar-only removal at weight twelve -/

noncomputable section
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap LatticeDag.Ordered
open SectorGap.LocalOrder.Quartic
namespace SectorGap.LocalOrder.Square

def source := singletRaw 0 1 * singletRaw 0 1

theorem source_mem : source ∈ polyDim 12 := by
  refine ⟨?_,fun u => by rw [source,map_mul,(singletRaw_mem 0 1).2 u]⟩
  unfold source singletRaw
  rw [Finset.sum_mul_sum]
  refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
  let v : Four := ((0,a),(1,a),(0,b),(1,b))
  refine Submodule.subset_span ⟨letters v, by simp [letters], (weight v).le, ?_⟩
  simp [letters,v,factor,LatticeGap.word,mul_assoc]

variable {n : ℕ} [NeZero n] (x : Site n) {a : ℝ} (ha : 0 < a) (U : Config n)

include ha in
theorem source_at : polyAt a U x source = (scale a * scale a) • (S x * S x) := by
  have e : polyAt a U x (singletRaw 0 1) = scale a • S x := by
    rw [singletRaw,S,map_sum,Finset.smul_sum]
    apply Finset.sum_congr rfl
    exact fun i _ => two_at x ha U (0,i) (1,i)
  rw [source,map_mul,e,smul_mul_assoc,mul_smul_comm,← mul_smul]

include ha in
theorem source_defect :
    read n (order (polyAt a U x source) - polyAt a U x source) =
      scale a * scale a * 4 := by
  rw [source_at x ha,map_smul,← smul_sub,map_smul,detects,smul_eq_mul]

include ha in
theorem obstruction (c : ℂ) :
    order (polyAt a U x source) ≠ polyAt a U x source - c • (1 : Obs n) := by
  intro e
  have h := source_defect x ha U
  rw [e,map_sub,map_sub,map_smul,read_one,smul_zero,sub_zero,sub_self] at h
  have nz : scale a ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ha _).ne'
  exact (mul_ne_zero (mul_ne_zero nz nz) (by norm_num : (4 : ℂ) ≠ 0)) h.symm

end SectorGap.LocalOrder.Square

#print axioms SectorGap.LocalOrder.Square.source_mem
#print axioms SectorGap.LocalOrder.Square.source_at
#print axioms SectorGap.LocalOrder.Square.source_defect
#print axioms SectorGap.LocalOrder.Square.obstruction
