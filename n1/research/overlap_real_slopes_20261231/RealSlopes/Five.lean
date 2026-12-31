import FirstPeriod.Six

/-! Five estimates, using the native size of the two analytic continuations. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open LatticeGap LatticeDag LatticeDag.Energy
open SlopeSelection Recon Recon.OnePt

open FirstPeriod

namespace RealSlopes

variable {fam : CouplingFamily} {S : Disk fam} {j l K : ℕ} {C₁ : ℝ}

structure Five {fam : CouplingFamily} (S : Disk fam) (l K : ℕ) (C₁ : ℝ) : Prop where
  size : Energy.PartitionSize S
  twist : Energy.TwistBound S
  point : PointFloor S (l*K)
  shift : Energy.CouplingShift fam l K C₁
  sign : Energy.EnergyNonneg S

theorem of_six {W : ℕ → ℕ → ℂ → ℂ} (form : Energy.Formulas S W)
    (e : Six S l K C₁) : Five S l K C₁ :=
  ⟨partitionSize form partitionHolomorphic e.coupling e.bound, e.twist, e.point, e.shift, e.sign⟩

theorem of_first (lat : Lattices fam j l) (hK : 0 < K) (h0 : 0 < C₁)
    (hI : fam.lo + 4*C₁ ≤ fam.hi)
    (size : Energy.PartitionSize S) (scalar : ScalarShift S l K C₁)
    (twist : Energy.TwistBound S) (first : Noncollapse S)
    (shift : Energy.CouplingShift fam l K C₁)
    (sign : Energy.EnergyNonneg S) : Five S l K C₁ := by
  exact ⟨size, twist, point_of_first lat hK h0 hI size first shift scalar, shift, sign⟩

theorem real_shift (h0 : 0 < C₁) (e : Five S l K C₁) (i N : ℕ)
    (x : ℝ) (hx : x ∈ Icc (fam.lo+C₁) fam.hi) :
    ∃ y ∈ Icc (x-C₁) x, (S.b (i+l*K) N x).re = (S.b i (N+K) y).re := by
  obtain ⟨y, hy, eq⟩ := e.shift i N x hx
  have hx' : x ∈ fam.I := ⟨by linarith [hx.1], hx.2⟩
  have hy' : y ∈ fam.I := ⟨by linarith [hx.1, hy.1], hy.2.trans hx.2⟩
  refine ⟨y, hy, ?_⟩
  rw [S.b_eq _ _ x hx', S.b_eq _ _ y hy', Complex.ofReal_re, Complex.ofReal_re, eq]

end RealSlopes

#print axioms RealSlopes.of_six
#print axioms RealSlopes.of_first
#print axioms RealSlopes.real_shift
