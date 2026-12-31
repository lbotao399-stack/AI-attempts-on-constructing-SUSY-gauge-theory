import ChargeLimit.CloverSplit

/-! Two separate column comparisons buy a simultaneous family of
comparisons, with coefficients independent of the test or slot. -/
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

lemma split_euclidean (z y : ℂ) (μ α : Fin 4) (b : Paper.Field) :
    euclideanRows z y μ α b =
      z * euclideanRows 1 0 μ α b + y * euclideanRows 0 1 μ α b := by
  cases b <;> simp [euclideanRows,Physical.Frames.block]

lemma split_test (D : Data) (z y : ℂ) (μ α : Fin 4)
    (j : Fin (k+1)) (l : Fin k → Paper.Field) (g : 𝓢(Points (k+1),ℂ)) :
    rowTest D (euclideanRows z y) μ α j l g =
      z * rowTest D (euclideanRows 1 0) μ α j l g +
      y * rowTest D (euclideanRows 0 1) μ α j l g := by
  simp only [rowTest,signedRow,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => by rw [split_euclidean z y]; ring

theorem combine (hl : L.Scaling) (ht : ConvergesAt L D (k+1))
    {α : Fin 4} {j : Fin (k+1)} {l : Fin k → Paper.Field}
    (hs : Compared L (family L u 0) (euclideanRows 1 0) α j l)
    (hu : Compared L (family L 0 v) (euclideanRows 0 1) α j l) (z y : ℂ) :
    Compared L (family L (fun n => z*u n) (fun n => y*v n)) (euclideanRows z y) α j l := by
  apply (compared_iff ht).mpr
  intro μ g hg
  simp_rw [split_sampled hl,split_test D z y]
  exact (((compared_iff ht).mp hs μ g hg).const_mul _).add
    (((compared_iff ht).mp hu μ g hg).const_mul _)

def Columns (L : Regulators) (u v : ℕ → ℂ) :=
  Aligned L 1 0 u 0 ∧ Aligned L 0 1 0 v

theorem Columns.aligned (h : Columns L u v) (hl : L.Scaling) (ht : ConvergesAt L D 2)
    (z y : ℂ) : Aligned L z y (fun n => z*u n) (fun n => y*v n) :=
  fun α a => combine hl ht (h.1 α a) (h.2 α a) z y

theorem Columns.transfer (h : Columns L u v) (B : Physical.TestFamily) (hb : BoundedLimit L)
    (z y : ℂ) :
    AuxSmall B L hb.converges.cutoff (family L (fun n => z*u n) (fun n => y*v n)) z y ↔
      Quiet B L z y :=
  Clover.transfer (h.aligned hb.converges.scaling (at_order hb.converges 2) z y) B hb

end ChargeLimit.Clover
