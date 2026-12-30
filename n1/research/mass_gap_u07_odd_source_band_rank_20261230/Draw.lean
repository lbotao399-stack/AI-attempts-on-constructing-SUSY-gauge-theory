import ParityRank.High
import ParityRank.Rows

/-! The same bare links, old occupations, comparison columns and paired tests on a draw. -/
noncomputable section
namespace ParityRank
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix Finset PairObserver MeasureTheory
open scoped Matrix.L2OpNorm ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GWAlgebra
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
open XuGap.PositiveHistory XuGap.OriginalMeasure
variable {n : ℕ} [NeZero n] {α : Type} [Fintype α] [DecidableEq α]
  {β m u v j : ℝ} {h r : ℕ} {μ : ℂ}

structure Draw (n : ℕ) [NeZero n] (α : Type) (h : ℕ) where
  U : Config n
  old : Matrix (Fin h) (Slot n) ℂ
  inverse : Matrix (Fin h) (Fin h) ℂ
  F : Matrix α (Slot n) ℂ
  G : Matrix α (Slot n) ℂ
  A : Matrix α (Slot n) ℂ
  B : Matrix α (Slot n) ℂ
  Y : Matrix α α ℂ

variable (p : Draw n α h)

def Draw.support (β : ℝ) : Prop :=
  gaugeDensity β p.U ≠ 0 ∧ p.F * chir = -p.F ∧ chir * p.Gᴴ = p.Gᴴ

def Draw.K (m : ℝ) := centered p.U m

def Draw.T (m : ℝ) :=
  VacuumRank.conditioned (p.K m) p.old p.inverse

def Draw.Z (m : ℝ) := p.F * p.T m * p.Gᴴ

def Draw.signal (m : ℝ) := trace (p.Z m)

def Draw.cost (m : ℝ) :=
  budget m (p.F * p.T m) (p.G * p.T m) (p.Z m) p.Y

def Draw.woven (m : ℝ) :=
  correction m (p.F * p.T m) (p.G * p.T m) (p.Z m) p.Y

def Draw.high (m v : ℝ) :=
  transfer p.F p.G p.A p.B (p.K m) v⁻¹

def Draw.mid (u v : ℝ) := masks p.U (interval u v)

def Draw.array (m u v : ℝ) := p.F * p.mid u v * p.K m * p.Gᴴ

omit [Fintype α] [DecidableEq α] in
theorem Draw.reserve (m : ℝ) : (p.K m - p.T m).rank ≤ h := by
  simpa only [Fintype.card_fin] using VacuumRank.change_rank (p.K m) p.old p.inverse

omit [DecidableEq α] in
theorem Draw.center_bound (hm : 0 < m) :
    ‖p.signal m * conj (p.signal m) - p.woven m‖ ≤ p.cost m :=
  four_price hm.le _ _ _ _

#print axioms ParityRank.Draw
#print axioms ParityRank.Draw.support
#print axioms ParityRank.Draw.K
#print axioms ParityRank.Draw.T
#print axioms ParityRank.Draw.Z
#print axioms ParityRank.Draw.signal
#print axioms ParityRank.Draw.cost
#print axioms ParityRank.Draw.woven
#print axioms ParityRank.Draw.high
#print axioms ParityRank.Draw.mid
#print axioms ParityRank.Draw.array
#print axioms ParityRank.Draw.reserve
#print axioms ParityRank.Draw.center_bound

end ParityRank
end
