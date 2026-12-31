import ChargeLimit.CubeRegulator

/-! A single matrix sequence and two sets of fixed-profile checks
suffice for every combination of the two columns. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Cube
variable {i j r s μ : Fin 4} {c : Bool}
variable {A B : Kernel}
open Ordered Filter
open scoped Topology SchwartzMap
variable {N : ℕ+} {L : Regulators} {Z : Normalizer} {z y : ℂ}
open LatticeWard (Compared ComparePairs euclideanRows ConvergesAt)
variable {G : ℕ → Normalizer}

lemma compare_iff (h : ∀ n, Equivariant (G n)) (L : Regulators)
    {k : ℕ} (j : Fin (k+1)) (l : Fin k → Paper.Field) (z y : ℂ) (α : Fin 4) :
    Compared L (family L G z y) (euclideanRows z y) α j l ↔
      Compared L (Clover.family L (fun n => z*colS G α n) (fun n => y*colT G α n))
        (euclideanRows z y) α j l := by
  simp only [Compared,family_eq h]

structure Calibration (L : Regulators) (G : ℕ → Normalizer) : Prop where
  equivariant : ∀ n, Equivariant (G n)
  invertible : ∀ n, IsUnit (G n)
  first : ComparePairs L (family L G 1 0) 1 0
  second : ComparePairs L (family L G 0 1) 0 1

theorem Calibration.both (h : Calibration L G) {D : Data}
    (hl : L.Scaling) (ht : ConvergesAt L D 2) (z y : ℂ) :
    ComparePairs L (family L G z y) z y := by
  intro α a
  rw [compare_iff h.equivariant]
  apply Clover.combine hl ht
  · have hs := (compare_iff h.equivariant _ _ _ _ _ _).mp (h.first α a)
    simpa only [one_mul,zero_mul,Pi.zero_def] using hs
  have hs := (compare_iff h.equivariant _ _ _ _ _ _).mp (h.second α a)
  simpa only [one_mul,zero_mul,Pi.zero_def] using hs

theorem Calibration.nonzero (h : Calibration L G) (n : ℕ) (α : Fin 4) :
    colS G α n ≠ 0 ∧ colT G α n ≠ 0 := by
  obtain ⟨a,b,_⟩ := (h.equivariant n).diagonal (h.invertible n) (side α)
  exact ⟨a,b⟩

theorem Calibration.quiet (h : Calibration L G) (B : Physical.TestFamily) (hb : BoundedLimit L)
    (z y : ℂ) :
    LatticeWard.AuxSmall B L hb.converges.cutoff (family L G z y) z y ↔
      LatticeWard.Quiet B L z y := by
  have ha : LatticeWard.Approaches (fun _ => euclideanRows z y) (euclideanRows z y) :=
    fun _ _ _ => tendsto_const_nhds
  have ht := h.both hb.converges.scaling (LatticeWard.at_order hb.converges 2) z y
  exact (ht.transfer B hb (fun n => (h.equivariant n).admissible _ _ _) ha).trans
    ((LatticeWard.word_test B hb ha).trans (LatticeWard.quiet_iff B hb z y).symm)

end ChargeLimit.Cube
