import Mathlib

/-! Compatible bounded two-sided blocks on an increasing actual band
family. Original gap_curl_locality (13) supplies the uniform Cauchy tails.
The output on a common finite-band core is constructed, not assumed. -/

noncomputable section

open Filter Topology

open scoped InnerProductSpace

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {P : ℕ → H →L[ℂ] H}

structure ActualLimitBlocks (P : ℕ → H →L[ℂ] H) where
  op : ℕ → ℕ → H →L[ℂ] H
  right : ∀ n {m k}, m ≤ k → op n k * P m = op n m
  tail : ∀ m, CauchySeq (fun n => op n m)

variable (B : ActualLimitBlocks P)

def ActualLimitBlocks.out (m : ℕ) : H →L[ℂ] H :=
  limUnder atTop (fun n => B.op n m)

theorem ActualLimitBlocks.out_tendsto (m : ℕ) :
    Tendsto (fun n => B.op n m) atTop (𝓝 (B.out m)) := by
  obtain ⟨A,hA⟩ := cauchySeq_tendsto_of_complete (B.tail m)
  rw [ActualLimitBlocks.out,hA.limUnder_eq]
  exact hA

theorem ActualLimitBlocks.out_right {m k : ℕ} (h : m ≤ k) :
    B.out k * P m = B.out m := by
  have ht := (B.out_tendsto k).mul_const (P m)
  exact tendsto_nhds_unique (ht.congr' (Eventually.of_forall fun n => B.right n h)) (B.out_tendsto m)

variable (hn : ∀ {m k}, m ≤ k → P k * P m = P m)

end XuGap
