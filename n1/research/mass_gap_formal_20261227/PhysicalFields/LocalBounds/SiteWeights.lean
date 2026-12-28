import LocalBounds.BoostSites
import LocalBounds.BoostGap

/-!
# Four ordered tests from the point transformations

The weights belong to the labels in the order scalar, null, offset,
primitive. Both orders are needed, including the order of the odd
operators. No weight is supplied for either product.
-/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap
open Compose Spectral Asymptotics
open Continuum

set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4300

attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}

variable {Λ W : Type*} [AddCommGroup W] [Module ℝ W] {t : Continuum.Tests W}
    {F : Continuum.PointFamily m Λ} {b : ContDiffBump (0:ℝ)} {a c d : Λ}
    {g : Generators m} (q : Charges g F.grade)

local notation "lo" => 𝓝[>] (0:ℝ)

variable (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    {n : Spatial} {ρ : ℝ} {j : ℝ} {L : Finset UniformGradient.Chart} {v : ℂ}


variable {P : ℕ → Ops D} {M R : ℝ} {N : ℕ}

open UniformGradient Displace.Terms
variable {r : ℝ}

def Compose.siteWeights (F : PointFamily m Λ) (p : Probe L) (ℓ : Fin 4 → Λ) : Prop :=
  spinWeight T (rayAxis p.spinor) 0 (F.point (ℓ 0)) ∧
  spinWeight T (rayAxis p.spinor) (3/2) (F.point (ℓ 1)) ∧
  spinWeight T (rayAxis p.spinor) (1/2) (F.point (ℓ 2)) ∧
  spinWeight T (rayAxis p.spinor) 2 (F.point (ℓ 3))

include unit mul strong motion in
theorem Compose.site_weights (loc : F.Local g q.positive t) (p : Probe L) (ℓ : Fin 4 → Λ)
    {x : ℕ → ℝ → physicalSite q p.spinor p.w} (hx : siteComponents F ℓ v x)
    (wt : siteWeights T F p ℓ) (i : Fin 8) (hi : i.val < 4) (r : ℝ) (hr : 1 ≤ r) :
    wordBoost T (rayAxis p.spinor) 2 (siteWord v x x i r) := by
  obtain ⟨S,A,E,B⟩ := wt
  rw [site_ordered q ℓ (p:=p) hx]
  have h {j k : ℝ} {a b : Λ} (ha : spinWeight T (rayAxis p.spinor) j (F.point a))
      (hb : spinWeight T (rayAxis p.spinor) k (F.point b)) (eq : j+k = 2) :
      wordBoost T (rayAxis p.spinor) 2 (orderedWord g q.positive F a b p.w r) :=
    eq ▸ ordered_boost g q.positive T unit mul strong motion loc p hr a b ha hb
  fin_cases i
  · exact h B S (by norm_num)
  · exact h S B (by norm_num)
  · exact h E A (by norm_num)
  · exact h A E (by norm_num)
  all_goals exact False.elim (by norm_num at hi)

#print axioms XuGap.Compose.site_weights
end XuGap
