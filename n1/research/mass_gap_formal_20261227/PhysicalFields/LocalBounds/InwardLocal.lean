import LocalBounds.CenteredLimits
import LocalBounds.SlotLimits

/-!
# Uniform-order local realization of the uncentered inward even product

The common support and degree survive both the scalar restoration and
the signed combination. A fixed positive separation is used for every
word before taking any radial finite part.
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
theorem Compose.inward_word_local (loc : F.Local g q.positive t) (p : Probe L)
    {x : ℕ → ℝ → physicalSite q p.spinor p.w} (hx : siteComponents F ℓ v x)
    (hb : F.parity (ℓ 3) = false)
    (ps : F.parity (ℓ 3) = F.parity (ℓ 0)) (pa : F.parity (ℓ 2) = F.parity (ℓ 1))
    (wt : siteWeights T F p ℓ) :
    ∃ d : ℕ, ∀ i : Fin 8, i.val < 4 → ∀ t : ℝ, 0 ≤ t →
      (fun e => inwardWord x e i t) ∈ localLimits g q.positive F T (rayAxis p.spinor) 2 2 d := by
  obtain ⟨d,a⟩ := centered_limits q T unit mul strong motion loc p hx ps pa wt
  let b := (F.point (ℓ 3)).order
  let N := localLimits g q.positive F T (rayAxis p.spinor) 2 2 (max d b)
  refine ⟨max d b,?_⟩
  intro i hi t ht
  let r := Real.exp (-t)
  have hr : r ∈ Ioc (0:ℝ) 1 := ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩
  obtain ⟨X,hX,lX⟩ := a i hi r hr
  obtain ⟨Y,hY,lY⟩ := slot_limits q T unit mul strong motion p hx hb wt i hi hr
  have h : X + v • Y ∈ N := N.add_mem
    (local_limits_mono g q.positive T hX (le_max_left _ _))
    (N.smul_mem v (local_limits_mono g q.positive T hY (le_max_right _ _)))
  refine local_limits_eq g q.positive T h ?_
  intro e he
  have lim : Tendsto (siteBlock 0 x x e i r) atTop (𝓝 (X e + v • Y e)) := by
    refine ((lX e he).add ((lY e he).const_smul v)).congr fun k => ?_
    exact (restore_slots (cutAt s e) (x k (r/2)) (x k (-(r/2))) v i).symm
  exact lim.limUnder_eq.symm

include unit mul strong motion in
theorem Compose.inward_local (loc : F.Local g q.positive t) (p : Probe L)
    {x : ℕ → ℝ → physicalSite q p.spinor p.w} (hx : siteComponents F ℓ v x)
    (hb : F.parity (ℓ 3) = false)
    (ps : F.parity (ℓ 3) = F.parity (ℓ 0)) (pa : F.parity (ℓ 2) = F.parity (ℓ 1))
    (wt : siteWeights T F p ℓ) :
    ∃ d : ℕ, ∀ t : ℝ, 0 ≤ t →
      (fun e => inwardM x e t) ∈ localLimits g q.positive F T (rayAxis p.spinor) 2 2 d := by
  obtain ⟨d,h⟩ := inward_word_local q T unit mul strong motion loc p hx hb ps pa wt
  let N := localLimits g q.positive F T (rayAxis p.spinor) 2 2 d
  refine ⟨d,fun t ht => ?_⟩
  exact N.smul_mem (halfDistance (-t) : ℂ) (N.add_mem
    (N.sub_mem (h 0 (by decide) t ht) (h 1 (by decide) t ht))
    (N.add_mem (h 2 (by decide) t ht) (h 3 (by decide) t ht)))

#print axioms XuGap.Compose.inward_word_local
#print axioms XuGap.Compose.inward_local
end XuGap
