import D4Bridge.FullPairs
import D4Bridge.OrderedSignal

/-! Recover the exact integer energy tests for each measured ordered pair. The exponential weight is unchanged in both directions. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι}
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointMultiplet Z.fields.susy V τ} {C : MultipletChart Z F} {s l : V}

variable {α : Type} {G : SphereFlows α} {ρ : SphereLaw}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A : AngleModes ρ G E} {O : WilsonTable E V} {ω : UnitSphere₃}

def orderedCut (C : MultipletChart Z F) (A : AngleModes ρ G E)
    (O : WilsonTable E V) (ω : UnitSphere₃) (b : Bool) (a w : V) (t : ℝ) :=
  (SiteData.rate b t) •
    (chartPair C (Real.exp (-t) • halfSite ω) (Real.exp (-t) • (-halfSite ω)) a w -
      C.full (O.value a w (1,A.eval ω) t))

theorem split_sites (hω : ω.val 0 = 0) (t : ℝ) :
    Real.exp (-t) • halfSite ω ≠ Real.exp (-t) • (-halfSite ω) := by
  intro e
  have h := smul_right_injective Spatial (Real.exp_pos (-t)).ne' e
  apply halfSite_ne hω
  apply smul_right_injective Spatial (show (2 : ℝ) ≠ 0 by norm_num)
  change (2:ℝ) • halfSite ω = (2:ℝ) • (0:Spatial)
  rw [smul_zero,two_smul]
  exact add_eq_zero_iff_eq_neg.mpr h

theorem ordered_reading (C : MultipletChart Z F) (A : AngleModes ρ G E)
    (O : WilsonTable E V) (hω : ω.val 0 = 0) (b : Bool) (a w : V) (t : ℝ) :
    bufferReading J (orderedCut C A O ω b a w t)
      (fun u v => orderedSignal C A O ω b a w u v t) := by
  exact ((chart_buffer C (split_sites hω t) a w).minus
    (point_reading C (O.value a w (1,A.eval ω) t))).times (SiteData.rate b t)

theorem ordered_corners (C : MultipletChart Z F) (A : AngleModes ρ G E)
    (O : WilsonTable E V) (hω : ω.val 0 = 0) (b : Bool) (a w : V)
    (m : ℕ) (K δ : ℝ) :
    energySignal Z m K δ (orderedSignal C A O ω b a w) ↔
      ∀ᶠ t in atTop, ∀ n, ‖J.dampedCut m (orderedCut C A O ω b a w t) n‖ ≤
        K * Real.exp (-δ*t) :=
  eventually_congr (Eventually.of_forall fun t =>
    (ordered_reading C A O hω b a w t).criterion Z m (K * Real.exp (-δ*t)))

#print axioms XuGap.NativeSchwartz.orderedCut
#print axioms XuGap.NativeSchwartz.split_sites
#print axioms XuGap.NativeSchwartz.ordered_reading
#print axioms XuGap.NativeSchwartz.ordered_corners
end XuGap.NativeSchwartz
