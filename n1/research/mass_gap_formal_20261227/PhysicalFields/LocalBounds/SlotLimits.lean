import LocalBounds.SiteDiamond
import LocalBounds.RestoreSlots

/-!
# Restoring the constant in the two scalar positions

Exactly two ordered products pick up a single weight-two point at its
actual site. Neither of the two fermion products changes.
-/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap
open Compose Spectral Asymptotics
open Continuum

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4300

attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}

variable {Λ W : Type*} [AddCommGroup W] [Module ℝ W] {t : Continuum.Tests W}
    {F : Continuum.PointFamily m Λ} {b : ContDiffBump (0:ℝ)} {a c : Λ}
    {g : Generators m} (q : Charges g F.grade)

local notation "lo" => 𝓝[>] (0:ℝ)

variable (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    {n : Spatial} {j : ℝ} {L : Finset UniformGradient.Chart} {v : ℂ}

open UniformGradient Displace.Terms
variable {r e : ℝ} {ℓ : Fin 4 → Λ}
local notation "OpH" => H →L[ℂ] H

include unit mul strong motion in
theorem Compose.slot_limits (p : Probe L)
    {x : ℕ → ℝ → physicalSite q p.spinor p.w} (hx : siteComponents F ℓ v x)
    (hb : F.parity (ℓ 3) = false) (wt : siteWeights T F p ℓ)
    (i : Fin 8) (hi : i.val < 4) (hr : r ∈ Ioc (0:ℝ) 1) :
    ∃ X : ℝ → OpH,
      X ∈ localLimits g q.positive F T (rayAxis p.spinor) 2 2 (F.point (ℓ 3)).order ∧
      ∀ e, 0 < e → Tendsto
        (fun j => correctionSlot (cutAt s e) (x j (r/2)) (x j (-(r/2))) i) atTop (𝓝 (X e)) := by
  let B := F.point (ℓ 3)
  let Y (a : Bool) (e : ℝ) := (m.tr e).orbit (B.block e) (sitePosition p.w r a)
  let N := localLimits g q.positive F T (rayAxis p.spinor) 2 2 B.order
  have localY (a : Bool) : Y a ∈ N :=
    single_local g q.positive T unit mul strong motion p ⟨hr.1.le,hr.2⟩ a hb wt.2.2.2
  have zero : ∃ X : ℝ → OpH, X ∈ N ∧ ∀ e : ℝ, 0 < e →
      Tendsto (fun _ : ℕ => (0:OpH)) atTop (𝓝 (X e)) :=
    ⟨0,N.zero_mem,fun _ _ => tendsto_const_nhds⟩
  fin_cases i
  · refine ⟨Y false,localY false,fun e he => ?_⟩
    refine (site_cut_limit g q.positive B he (sitePosition p.w r false)).congr fun j => ?_
    exact congrArg (cutAt s e) (first_component F ℓ hx 0 j r).symm
  · refine ⟨Y true,localY true,fun e he => ?_⟩
    refine (site_cut_limit g q.positive B he (sitePosition p.w r true)).congr fun j => ?_
    exact congrArg (cutAt s e) (second_component F ℓ hx 1 j r).symm
  · exact zero
  · exact zero
  all_goals exact False.elim (by norm_num at hi)

#print axioms XuGap.Compose.slot_limits
end XuGap
