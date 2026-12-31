import ChargeLimit.CloverTransfer

/-! Finite expectation and the joint smear are linear in the two
bare columns, without positivity or an assumption on the partition. -/
noncomputable section
open Paper Matrix MeasureTheory
namespace ChargeLimit.Clover
variable {N : ℕ+} {x y : Lattice N} {U : GaugeField N} {i j : Fin 4} {s t : Bool}
open ChargeLimit.Finite
open ChargeLimit.LatticeWard Contact
variable {β : ℝ} {c : SU2 → ℝ} {Z : MatrixZ} {k : ℕ}
open Ordered Filter
open scoped Topology SchwartzMap
variable {L : Regulators} {u v : ℕ → ℂ} {D : Data}

lemma split_current (z y s t : ℂ) (x : Lattice N) (μ α : Fin 4)
    (U : GaugeField (N*2)) :
    current (z*s) (y*t) x μ α U =
      z • current s 0 x μ α U + y • current 0 t x μ α U := by
  simp only [current,Physical.Frames.block,Matrix.add_apply,Matrix.smul_apply,zero_mul,
    smul_eq_mul,add_zero,zero_add,Finset.smul_sum,smul_smul,mul_assoc,add_smul,
    Finset.sum_add_distrib]

lemma split_pair {O : Observable N} (hO : Tame O) (β : ℝ) (hc : IsCutoff c)
    (z y s t : ℂ) (x : Lattice N) (μ α : Fin 4) :
    pair β c O (current (z*s) (y*t) x μ α) =
      z * pair β c O (current s 0 x μ α) + y * pair β c O (current 0 t x μ α) := by
  have h := expect_sub
    ((readable β hc (hO.mul (admissible N s 0 x μ α))).scale z)
    ((readable β hc (hO.mul (admissible N 0 t x μ α))).scale (-y))
  rw [expect_scale,expect_scale] at h
  simp only [neg_smul,sub_neg_eq_add,neg_mul] at h
  simp only [pair,split_current,mul_add,mul_smul_comm]
  exact h

lemma split_sampled (hl : L.Scaling) (z y : ℂ) (u v : ℕ → ℂ)
    (μ α : Fin 4) (j : Fin (k+1)) (l : Fin k → Paper.Field)
    (n : ℕ) (g : 𝓢(Points (k+1),ℂ)) :
    sampled L (insertWeights L (family L (fun n => z*u n) (fun n => y*v n)) μ α j l) n g =
      z * sampled L (insertWeights L (family L u 0) μ α j l) n g +
      y * sampled L (insertWeights L (family L 0 v) μ α j l) n g := by
  simp only [sampled,weigh_eq,insertWeights,inserted,family,Pi.zero_apply,
    split_pair (smooth_letters _ _ _).tame _ hl.cutoff,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

end ChargeLimit.Clover
