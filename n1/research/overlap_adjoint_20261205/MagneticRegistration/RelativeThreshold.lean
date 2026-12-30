import DividedPair
import RegisteredPatch

/-!
# A single physical threshold with no intermediate sign constraint or separate vacuum expansion
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators ComplexConjugate
open Filter Topology Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeTorusWeight (Site)
open XuGap.ActualMagneticSignedPaths (Step)
open XuGap.ActualNativeStationaryRows (RowTerm)
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5000

variable {m n k : ℕ} [NeZero n] [NeZero m] {a M : ℝ}
variable {Λ : Type} {i j : FullIndex n} {A : Config n}

variable {σ : HistoryScale} {t : PrimaryHistory}

open XuGap.MagneticFock947
open Module Submodule
variable {S : MagneticScales} {p : PatchChoice} {W R J r e : ℝ}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
variable {v : Chosen p S σ.provider.ceiling σ.provider.a r J R e}
variable {w : VacuumTime S σ.provider.ceiling σ.provider.a r W}
variable {U V : Config S.n}

open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure)
variable {b : Micro S} {d : ℝ}
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩

local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable (h : TaylorHistory t σ) (b : Micro S) (side : t.side t.depth = S.n)
variable (L : σ.L = b.L) (N : t.depth = b.N) (z : HistoryBonds t)
variable (f g : StepDensities t)
variable (v : Chosen p S σ.provider.ceiling σ.provider.a r J R e)
variable (w : VacuumTime S σ.provider.ceiling σ.provider.a r W)

theorem TaylorHistory.relative_threshold
    (c : g.starts (b.pair (3^p.j)) (h.finest b side L N)) (u : h.pairRows side g v k)
    {M : ℕ} (m : 0 < M) (time : fineTime p M b.side)
    (Z : ℕ → ℝ) (first : Z 0 = b.vac.compensated)
    (pZ : ∀ i, 0 < i → i ≤ t.depth → 0 < Z i) (top : Z t.depth ≤ S.upper)
    {δ : ℝ} (pos : 0 < δ)
    (budget : ∑ i ∈ Finset.range t.depth, z.excess (g.divide Z) i ≤ (1-δ) * quotientBound S) :
    0 < b.vac.integral ∧ 0 < (b.pair (3^p.j)).integral ∧
    0 < δ * quotientBound S ∧ δ * quotientBound S ≤ b.quotient (3^p.j) := by
  obtain ⟨a,d,_⟩ := raw_sector_margins (b:=b) m time
  have w : ∀ i ≤ t.depth, 0 < Z i := by
    intro i l
    rcases i with _|i
    · rw [first]
      exact mul_pos (Real.exp_pos _) a
    exact pZ _ (Nat.succ_pos _) l
  have p₀ : quotientBound S ≤ pairPriceFloor v / Z t.depth :=
    (price_le S (center v.terminal) v.terminal.chart).trans
      (div_le_div_of_nonneg_left (pair_price_positive v).le (w _ le_rfl) top)
  refine ⟨a,d,mul_pos pos (price_positive S),le_trans ?_
    (h.relative_floor b side L N z g v c u Z w first)⟩
  linarith only [budget,p₀]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.TaylorHistory.relative_threshold
