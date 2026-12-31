import FirstPeriod.Bounds

/-! Six physical estimates along the actual family. The predecessor comparison is only an optional supplier. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open LatticeGap LatticeDag LatticeDag.Energy
open SlopeSelection Recon Recon.OnePt

namespace FirstPeriod

variable {fam : CouplingFamily} {S : Disk fam} {j l K : ℕ} {C₁ : ℝ}

structure Six {fam : CouplingFamily} (S : Disk fam) (l K : ℕ) (C₁ : ℝ) : Prop where
  bound : Energy.PartitionBound S
  twist : Energy.TwistBound S
  point : PointFloor S (l*K)
  coupling : Energy.CouplingRate S
  shift : Energy.CouplingShift fam l K C₁
  sign : Energy.EnergyNonneg S

theorem of_first (lat : Lattices fam j l) (hK : 0 < K) (h0 : 0 < C₁)
    (hI : fam.lo + 4*C₁ ≤ fam.hi)
    {W : ℕ → ℕ → ℂ → ℂ} (form : Energy.Formulas S W)
    (bound : Energy.PartitionBound S) (scalar : ScalarShift S l K C₁)
    (twist : Energy.TwistBound S) (first : Noncollapse S)
    (coupling : Energy.CouplingRate S) (shift : Energy.CouplingShift fam l K C₁)
    (sign : Energy.EnergyNonneg S) : Six S l K C₁ := by
  have size := partitionSize form partitionHolomorphic coupling bound
  exact ⟨bound, twist, point_of_first lat hK h0 hI size first shift scalar, coupling, shift, sign⟩

theorem six_of_seven (lat : Lattices fam j l) (hK : 0 < K) (h0 : 0 < C₁)
    (hI : fam.lo + 4*C₁ ≤ fam.hi)
    {W : ℕ → ℕ → ℂ → ℂ} (form : Energy.Formulas S W)
    (e : SlopeSelection.Seven S l K C₁) : Six S l K C₁ :=
  of_first lat hK h0 hI form e.bound e.scalar e.twist
    (noncollapse_of_small (Nat.mul_pos lat.pos hK) e.small) e.coupling e.shift e.sign

theorem original_shift (h0 : 0 < C₁) (e : Six S l K C₁) (i N : ℕ)
    (x : ℝ) (hx : x ∈ Icc (fam.lo+C₁) fam.hi) :
    ∃ y ∈ Icc (x-C₁) x, (S.b (i+l*K) N x).re = (S.b i (N+K) y).re := by
  obtain ⟨y, hy, eq⟩ := e.shift i N x hx
  have hx' : x ∈ fam.I := ⟨by linarith [hx.1], hx.2⟩
  have hy' : y ∈ fam.I := ⟨by linarith [hx.1, hy.1], hy.2.trans hx.2⟩
  refine ⟨y, hy, ?_⟩
  rw [S.b_eq _ _ x hx', S.b_eq _ _ y hy', Complex.ofReal_re, Complex.ofReal_re, eq]

theorem original_real (S : Disk fam) (i N : ℕ) (x : ℝ) (hx : x ∈ fam.I) :
    (S.F i N x).im = 0 ∧ 0 < (S.F i N x).re ∧ (S.FP i N x).im = 0 ∧
    0 ≤ (S.FP i N x).re ∧ (S.b i N x).im = 0 := by
  rw [S.F_eq i N x hx, S.FP_eq i N x hx, S.b_eq i N x hx]
  exact ⟨rfl, mul_pos (Real.exp_pos _) (ZA_eq fam x i N).1, rfl,
    (mul_pos (Real.exp_pos _) (magnetic_pos fam x i N)).le, rfl⟩

end FirstPeriod

#print axioms FirstPeriod.of_first
#print axioms FirstPeriod.six_of_seven
#print axioms FirstPeriod.original_shift
#print axioms FirstPeriod.original_real
