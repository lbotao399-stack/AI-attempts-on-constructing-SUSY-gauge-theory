import DensityExcess
import WideThreshold

/-!
# Relative comparison with the exact microscopic vacuum and a free sequence of positive scalar factors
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

theorem HistoryBonds.relative (K : ℕ) (a : g.starts (b.pair K) (h.finest b side L N))
    (Z : ℕ → ℝ) (pZ : ∀ i ≤ t.depth, 0 < Z i) (first : Z 0 = b.vac.compensated)
    (E : Set (Config S.n)) (hE : MeasurableSet E) :
    (∫ V in E, g.lastValue side V ∂linkMeasure S.n) / Z t.depth -
      ∑ i ∈ Finset.range t.depth, z.excess (g.divide Z) i ≤ b.quotient K := by
  let r := (PatchTest.onSet E hE).onGrid side
  have w := z.ceiling r (g.divide Z) (fun U =>
    div_nonneg ((StepDensities.initial a).1 U) (pZ _ (Nat.zero_le _)).le)
  have d := (sub_le_sub_left (z.loss_le r (g.divide Z)) _).trans w
  unfold r at d
  rw [PatchTest.read_grid,PatchTest.set_read] at d
  change (∫ V in E, (g.divide Z).lastValue side V ∂linkMeasure S.n) -
    ∑ i ∈ Finset.range t.depth, z.excess (g.divide Z) i ≤
      ∫ U, g.value 0 (Nat.zero_le _) U / Z 0 ∂linkMeasure (t.side 0) at d
  simp_rw [g.last_divide Z side] at d
  rw [integral_div,integral_div,(StepDensities.initial a).2,first,micro_quotient] at d
  exact d

theorem TaylorHistory.relative_floor (c : g.starts (b.pair (3^p.j)) (h.finest b side L N))
    (u : h.pairRows side g v k) (Z : ℕ → ℝ) (pZ : ∀ i ≤ t.depth, 0 < Z i)
    (first : Z 0 = b.vac.compensated) :
    pairPriceFloor v / Z t.depth - ∑ i ∈ Finset.range t.depth, z.excess (g.divide Z) i ≤
      b.quotient (3^p.j) := by
  refine le_trans ?_ (z.relative h b side L N g _ c Z pZ first _
    (patch_measurable (center v.terminal) ((S.n:ℝ)⁻¹^4)))
  apply sub_le_sub_right
  apply div_le_div_of_nonneg_right _ (pZ _ le_rfl).le
  have d := setIntegral_mono_ae_restrict (μ:=linkMeasure S.n)
    (s:=patch (center v.terminal) ((S.n:ℝ)⁻¹^4)) (f:=fun _ => margin S)
    (integrable_const _).integrableOn
    (changeGrid_integrable side.symm (g.int t.depth le_rfl)).integrableOn
  rw [← show (∫ _ in patch (center v.terminal) ((S.n:ℝ)⁻¹^4), margin S ∂linkMeasure S.n)
      = pairPriceFloor v by rw [setIntegral_const,smul_eq_mul]; rfl]
  apply d
  filter_upwards [u,ae_restrict_mem (μ:=linkMeasure S.n) (patch_measurable _ _)] with V a q
  exact (a q).lower

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.HistoryBonds.relative
#print axioms XuGap.MagneticGrid.TaylorHistory.relative_floor
