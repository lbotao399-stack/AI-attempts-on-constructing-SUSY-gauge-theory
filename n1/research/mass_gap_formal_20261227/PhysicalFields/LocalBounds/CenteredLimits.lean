import LocalBounds.SiteDiamond
import LocalBounds.OrderWords

/-!
# Centered ordered pairs at any strictly positive radius up to one

The shell shift is chosen after the radius. It controls the common
degree while leaving every finite-energy limit unchanged.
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
theorem Compose.inward_site_weights (loc : F.Local g q.positive t) (p : Probe L)
    (wt : siteWeights T F p ℓ) (i : Fin 8) (hi : i.val < 4) (hr : 0 < r) :
    wordBoost T (rayAxis p.spinor) 2
      (orderedWord g q.positive F (ℓ (siteTag i false)) (ℓ (siteTag i true)) p.w r) := by
  obtain ⟨S,A,E,B⟩ := wt
  have h {j k : ℝ} {a b : Λ} (ha : spinWeight T (rayAxis p.spinor) j (F.point a))
      (hb : spinWeight T (rayAxis p.spinor) k (F.point b)) (eq : j+k = 2) :
      wordBoost T (rayAxis p.spinor) 2 (orderedWord g q.positive F a b p.w r) :=
    eq ▸ inward_boost g q.positive T unit mul strong motion loc p hr a b ha hb
  fin_cases i
  · exact h B S (by norm_num)
  · exact h S B (by norm_num)
  · exact h E A (by norm_num)
  · exact h A E (by norm_num)
  all_goals exact False.elim (by norm_num at hi)

include unit mul strong motion in
theorem Compose.centered_limits (loc : F.Local g q.positive t) (p : Probe L)
    {x : ℕ → ℝ → physicalSite q p.spinor p.w} (hx : siteComponents F ℓ v x)
    (ps : F.parity (ℓ 3) = F.parity (ℓ 0)) (pa : F.parity (ℓ 2) = F.parity (ℓ 1))
    (wt : siteWeights T F p ℓ) :
    ∃ d : ℕ, ∀ i : Fin 8, i.val < 4 → ∀ r ∈ Ioc (0:ℝ) 1, ∃ X : ℝ → OpH,
      X ∈ localLimits g q.positive F T (rayAxis p.spinor) 2 2 d ∧
      ∀ e, 0 < e → Tendsto (siteBlock v x x e i r) atTop (𝓝 (X e)) := by
  obtain ⟨d,hd⟩ := inward_order g q.positive loc p.spatial p.unit ℓ
  refine ⟨d,?_⟩
  intro i hi r hr
  obtain ⟨k,hk⟩ := rayFloor_small hr.1
  obtain ⟨K,hK⟩ := hd k
  let W := orderedWord g q.positive F (ℓ (siteTag i false)) (ℓ (siteTag i true)) p.w r
  have parity : F.parity (ℓ (siteTag i false)) = F.parity (ℓ (siteTag i true)) := by
    fin_cases i
    · exact ps
    · exact ps.symm
    · exact pa
    · exact pa.symm
    all_goals exact False.elim (by norm_num at hi)
  have hW := hK i r hk
  have h := word_local_limits g q.positive T hW
    (fun j => ordered_inside g q.positive F _ _ p hr parity (k+j))
    (shift_boost T (inward_site_weights q T unit mul strong motion loc p wt i hi hr.1) k)
  refine ⟨_,h,?_⟩
  intro e he
  have a : Tendsto (fun j => cutAt s e (W (k+j))) atTop
      (𝓝 (wordValue s (fun j => W (k+j)) e)) := cauchy_lim (hW.2 e he).1
  have eq : siteBlock v x x e i r = fun j => cutAt s e (W j) := by
    funext j
    rw [siteBlock,site_ordered q ℓ (p:=p) hx]
  rw [eq]
  exact (tendsto_add_atTop_iff_nat k).mp (by simpa only [add_comm] using a)

#print axioms XuGap.Compose.inward_site_weights
#print axioms XuGap.Compose.centered_limits
end XuGap
