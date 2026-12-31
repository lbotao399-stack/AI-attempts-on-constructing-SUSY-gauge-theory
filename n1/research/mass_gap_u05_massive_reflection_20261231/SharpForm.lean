import MassBridge.VacuumFactor

/-! Sufficient finite-volume test in an arbitrary complex direction. Real positivity is needed only at the last endpoint. -/
noncomputable section
namespace MassBridge
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate ComplexOrder
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords ThermalWords BoundaryWords
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualMicroscopicRowsU01 LatticeDag.Periodic
open LatticeDag.BoundsSplit LatticeDag.OneMap
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {U : Config n}
variable {β u m s r t η : ℝ} {a : Fin 4} {d : ℕ}
variable {tr : Trajectory} {i N k l : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
open XuGap.OriginalMeasure XuGap.ActualU1SignScalarU01 XuGap.ActualU1SourceWellDefinedU01
open XuGap.ActualU2VacuumSign XuGap.ActualU2PfaffianBinomial
open XuGap.ActualU2PfaffianCongruence XuGap.ActualU2AdmittedSkew
open SeaDisk
variable {A : Op n}
variable {Y : Fin k → Fin k → Config n → Obs n} {F : Fin k → Config n → Obs n}

def sharpForm (β m : ℝ) (Y : Fin k → Fin k → Config n → Obs n) :=
  fun x y => expect β m (Y x y)

theorem sharp_entry (hn : EvenBox n) (p : 0 < m) (b : m ≤ 1) (hd : deep u d)
    (hr : 0 < r) (g : ∀ x y, Y x y ∈ Good n) (y : ∀ x y, Due β u m r (Y x y))
    (a : Fin 4) (i j : Fin k) :
    ‖sharpForm β m Y i j - quotient n a β u m d * responseMatrix a β u m d 0 Y i j‖ ≤ r := by
  have he := box_even hn
  have q := norm_pos_iff.mpr (same_nonzero he p b β)
  have e := same_time hn (g i j) p b hd (mul_pos hr q) (y i j)
  change ‖linkRead β (sharpValue (Y i j) m) / denominator (n:=n) β m - _‖ ≤ r
  rw [quotient,responseMatrix,div_mul_div_comm,mul_comm _ (costMatrix _ _ _ _ _ _ _ _ _),
    mul_div_mul_right _ _ (cost_ne he p.le b a β u d 0),← sub_div,norm_div,
    div_le_iff₀ q,norm_sub_rev,costMatrix,moment_start]
  exact e

theorem sharp_form (hn : EvenBox n) (ph : ∀ i, Physical a (F i)) (h : Joined a F Y)
    (g : ∀ x y, Y x y ∈ Good n)
    (p : 0 < m) (b : m < 1) (hb : 0 ≤ β) (hu : 0 ≤ u) (hd : deep u d)
    (hr : 0 < r) (r1 : r ≤ 1) (z : Due β u m r (1 : Config n → Obs n))
    (y : ∀ x y, Due β u m r (Y x y)) (c : Fin k → ℂ)
    (e : signedMass a β u m d Y c (surface a u d) ≤ r) :
    CloseForm (sharpForm β m Y) c ((price c+2)*r) := by
  obtain ⟨t,v,w,x⟩ := vacuum_factor hn p b.le hd hr r1 z a
  apply direct_close hn ph h g p.le b hb hu hr.le c e v.le w
  rw [← x]
  exact sharp_entry hn p b.le hd hr g y a

#print axioms MassBridge.sharpForm
#print axioms MassBridge.sharp_entry
#print axioms MassBridge.sharp_form

end MassBridge
end
