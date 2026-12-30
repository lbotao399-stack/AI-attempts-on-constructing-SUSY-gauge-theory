import Recovered.Haar
import HeldUpper
import WideIntegral

/-! A weak comparison with the entire tagged price can replace fieldwise identification of the vacuum. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
open XuGap.MagneticFock947
open Filter Topology MeasureTheory
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
open XuGap.ActualStationaryReflectedGraphRegistration948
open XuGap.ActualMagneticGraphProjector
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
variable {p : PatchChoice} {S : MagneticScales} {d : Caps}
variable {a r J D e W b : ℝ} {U V : Config S.n}
variable {t : Scale p S d a r J D e W} {z : Table d S.n a}
variable {q : U ∈ patch (reference p.s.ε S.n) ((S.n:ℝ)⁻¹^4)}
variable {h : V ∈ patch 1 ((S.n:ℝ)⁻¹^2)}
open XuGap.NativePTransitions947 (Mat)
open scoped Matrix.L2OpNorm
variable {G B β : ℝ}
variable {g : Law p.s S d} {k : ℕ}
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {L : Micro S} {δ η : ℝ}
variable {Y : Readings t z g k} {T : Chain L.side S.n}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

def explicitCeiling (L : Micro S) :=
  Real.exp (-L.u)*(Real.exp L.β)^(6*L.side^4)

theorem elementary_bound (L : Micro S) :
    L.vac.compensated ≤ explicitCeiling L :=
  mul_le_mul_of_nonneg_left (vacuum_upper L) (Real.exp_pos _).le

theorem absolute_ratio (a : Exchange Y L T δ η) (u : δ < pairPriceFloor t.pair)
    (v : η < vacuumPriceFloor S) :
    0 < (pairPriceFloor t.pair - δ)/explicitCeiling L ∧
    (pairPriceFloor t.pair - δ)/explicitCeiling L ≤ L.quotient (3^p.j) :=
  paid_ratio a u v (elementary_bound _)

theorem tag_int (f : Ω → Tagged S.n) (j : ℕ)
    {w : Ω → ℝ} (i : Integrable w μ)
    (h : ∀ᵐ x ∂μ, Real.exp (f x).price ≤ w x) :
    (∫ x, (f x).read j ∂μ) ≤ ∫ x, w x ∂μ := by
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le i
  filter_upwards [h] with x e
  rw [Real.norm_eq_abs]
  exact (tagged_read _ _).trans e

theorem weak_ceiling (L : Micro S) (T : Chain L.side S.n)
    (f : ℕ → Ω → Tagged S.n) (w : ℕ → Ω → ℝ)
    (i : ∀ j, Integrable (w j) μ)
    (h : ∀ j, ∀ᵐ x ∂μ, Real.exp (f j x).price ≤ w j x)
    (b : Tendsto (fun j => ∫ x, (f j x).read j ∂μ) atTop
      (𝓝 (∫ U, atTerminal T L.vac U ∂linkMeasure S.n)))
    (c : ∀ ε : ℝ, 0 < ε → ∃ᶠ j in atTop, (∫ x, w j x ∂μ) ≤ S.upper+ε) :
    L.vac.compensated ≤ S.upper := by
  rw [terminal_original] at b
  by_contra! g
  have r := c ((L.vac.compensated-S.upper)/2) (by linarith only [g])
  have a := le_of_tendsto_of_frequently b
    (r.mono (fun j d => (tag_int (f j) j (i j) (h j)).trans d))
  linarith only [a,g]

#print axioms XuGap.MagneticGrid.Recovered.explicitCeiling
#print axioms XuGap.MagneticGrid.Recovered.elementary_bound
#print axioms XuGap.MagneticGrid.Recovered.absolute_ratio
#print axioms XuGap.MagneticGrid.Recovered.tag_int
#print axioms XuGap.MagneticGrid.Recovered.weak_ceiling

end XuGap.MagneticGrid.Recovered
end
