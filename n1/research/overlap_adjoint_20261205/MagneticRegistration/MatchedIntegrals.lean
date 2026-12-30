import PatchCorrections

/-!
# Recover the two compensated microscopic integrals on one fitted history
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

def TaylorHistory.emptyRows (k : ℕ) : Prop :=
  ∀ᵐ V ∂(linkMeasure S.n).restrict (patch 1 ((S.n:ℝ)⁻¹^2)),
    ∀ q : V ∈ patch 1 ((S.n:ℝ)⁻¹^2), atVacuum h side w q k (f.lastValue side V)

def TaylorHistory.pairRows (k : ℕ) : Prop :=
  ∀ᵐ U ∂(linkMeasure S.n).restrict (patch (center v.terminal) ((S.n:ℝ)⁻¹^4)),
    ∀ q : U ∈ patch (center v.terminal) ((S.n:ℝ)⁻¹^4),
      atMarked h side v q k (g.lastValue side U)

theorem TaylorHistory.empty_floor (a : f.starts b.vac (h.finest b side L N))
    (u : h.emptyRows side f w k) :
    vacuumPriceFloor S - z.patchLoss f side 1 ((S.n:ℝ)⁻¹^2) ≤ b.vac.compensated := by
  apply z.patch_floor f a side 1 ((S.n:ℝ)⁻¹^2) (vacuumMargin S)
  filter_upwards [u,ae_restrict_mem (μ:=linkMeasure S.n) (patch_measurable _ _)] with V e q
  exact (e q).lower

theorem TaylorHistory.pair_floor (c : g.starts (b.pair (3^p.j)) (h.finest b side L N))
    (u : h.pairRows side g v k) :
    pairPriceFloor v - z.patchLoss g side (center v.terminal) ((S.n:ℝ)⁻¹^4) ≤
      (b.pair (3^p.j)).compensated := by
  apply z.patch_floor g c side (center v.terminal) ((S.n:ℝ)⁻¹^4) (margin S)
  filter_upwards [u,ae_restrict_mem (μ:=linkMeasure S.n) (patch_measurable _ _)] with U e q
  exact (e q).lower

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.TaylorHistory.empty_floor
#print axioms XuGap.MagneticGrid.TaylorHistory.pair_floor
