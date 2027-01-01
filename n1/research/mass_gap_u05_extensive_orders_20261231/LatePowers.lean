import LinkVolume.Conversion
import SeaDisk.Later

/-! Any finite initial block of dyadic moment tests can be discarded. The full coefficients are recovered from later ordinary moments including the contacts. -/
noncomputable section
namespace LinkVolume
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped Matrix Matrix.L2OpNorm ComplexOrder BigOperators
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1WilsonGapAlgebraU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU2GaugeMass XuGap.ActualU2APShiftPower
open XuGap.ActualU2FlatKinetic XuGap.ActualU2FlatInvertibility
open XuGap.ActualU2GWAlgebra XuGap.ActualU2PfaffianBinomial
variable {n : ℕ} [NeZero n] {U V : Config n} {A B T : Op n}
variable {k : ℕ} {μ : Fin 4} {β δ r t : ℝ}
open SeaDisk
open XuGap.ActualU1SignScalarU01
open scoped Classical
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1AdjointChordU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1MatrixSpectralU01
open MeasureTheory XuGap.ActualU1GaugeContinuityU01
variable {c ε : ℝ} {u v : SU2} {P Q : Mat2}
open BoundaryWords ThermalWords TwistedVacuum PairedWords
open LatticeGap XuGap.ActualU1SourceWellDefinedU01
variable {ρ : ℝ} {g : Geometry}
open LatticeDag.BoundsSplit LatticeDag.Ordered
variable {tr : Trajectory} {i N j l m d b : ℕ}
variable {f : ℕ → ℕ}

def Late (tr : Trajectory) (i : ℕ) : Prop :=
  ∃ b, ∀ᶠ N in atTop, ∀ k, b ≤ k → capped tr i N k b

omit [NeZero n] in
theorem late_order (a : 0 < j) (h : j ≤ pairCount n)
    (t : b ≤ (pairCount n).log2) :
    ∃ k, b ≤ k ∧ k ≤ (pairCount n).log2 ∧ j ≤ testOrder n k ∧
      testOrder n k ≤ 2^(b+1)*j := by
  obtain ⟨e,r,v⟩ := test_window a h
  refine ⟨max b j.log2,le_max_left _ _,max_le t e,?_,?_⟩
  · exact r.trans (min_le_min le_rfl
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ (le_max_right _ _))))
  rcases le_total b j.log2 with u|u
  · rw [max_eq_right u]
    exact v.trans (Nat.mul_le_mul_right j
      (by simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ b+1 by omega)))
  rw [max_eq_left u]
  exact (min_le_right _ _).trans (Nat.le_mul_of_pos_right _ a)

theorem Late.controls (a : Late tr i) : GlobalBound tr i := by
  obtain ⟨b,h⟩ := a
  refine ⟨b*2^(b+1),?_⟩
  filter_upwards [h,scale_ge tr 1,sites_grow tr i (2^b)] with N e t p
  have m := full_count tr i N
  have q : b ≤ (pairCount (tr.size i N)).log2 :=
    (Nat.le_log2 ((sites_pos tr i N).trans_le m).ne').mpr (p.le.trans m)
  intro j hj
  have he := (tr.lattice i N).even
  rcases j.eq_zero_or_pos with rfl|u
  · simp [moment_zero he]
  obtain ⟨k,l,r,s,v⟩ := late_order u hj q
  apply (global_upper he _ _ _).mpr
  apply le_trans (from_later he _ s (min_le_left _ _) (e k l r))
  rw [pow_mul,← pow_mul (scale tr N^b)]
  exact pow_le_pow_right₀ (one_le_pow₀ t) v

#print axioms LinkVolume.Late
#print axioms LinkVolume.late_order
#print axioms LinkVolume.Late.controls

end LinkVolume
end
