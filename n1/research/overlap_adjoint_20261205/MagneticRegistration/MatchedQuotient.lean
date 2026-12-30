import MatchedIntegrals

/-!
# A retained fraction of the marked patch and the same corrected vacuum suffice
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

theorem TaylorHistory.matched_quotient
    (a : f.starts b.vac (h.finest b side L N))
    (c : g.starts (b.pair (3^p.j)) (h.finest b side L N))
    (u : h.emptyRows side f w k) (q : h.pairRows side g v k)
    (pos : z.patchLoss f side 1 ((S.n:ℝ)⁻¹^2) < vacuumPriceFloor S)
    {δ : ℝ} (d : 0 < δ)
    (small : z.patchLoss g side (center v.terminal) ((S.n:ℝ)⁻¹^4) ≤ (1-δ)*pairPriceFloor v)
    (top : (∫ V, f.lastValue side V ∂linkMeasure S.n) - z.loss (PatchTest.full _) f ≤ S.upper) :
    0 < b.vac.integral ∧ 0 < (b.pair (3^p.j)).integral ∧
      0 < δ * quotientBound S ∧ δ * quotientBound S ≤ b.quotient (3^p.j) := by
  rw [z.uncut f a side] at top
  have hv := (sub_pos.mpr pos).trans_le (h.empty_floor b side L N z f w a u)
  have hp : δ * pairPriceFloor v ≤ (b.pair (3^p.j)).compensated := by
    refine le_trans ?_ (h.pair_floor b side L N z g v c q)
    linarith only [small]
  have s := mul_pos d (pair_price_positive v)
  refine ⟨pos_of_mul_pos_right hv (Real.exp_pos (-b.u)).le,
    pos_of_mul_pos_right (s.trans_le hp) (Real.exp_pos (-b.u)).le,
    mul_pos d (price_positive S),?_⟩
  rw [← micro_quotient]
  refine (mul_le_mul_of_nonneg_left (price_le S (center v.terminal) v.terminal.chart) d.le).trans ?_
  change δ * (pairPriceFloor v / S.upper) ≤ _
  rw [← mul_div_assoc]
  exact (div_le_div_of_nonneg_left s.le hv top).trans (div_le_div_of_nonneg_right hp hv.le)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.TaylorHistory.matched_quotient
