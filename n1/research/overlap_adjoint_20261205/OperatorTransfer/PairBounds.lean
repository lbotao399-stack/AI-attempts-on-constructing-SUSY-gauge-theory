import CompanionWeight
import NarrowWord
import EvenTransfer
import GradedCut

/-!
# Both orders of the two charge pairs in one transfer frame

The axis and all four transfer coordinates stay fixed when changing
the charge. The signed charge weight is the only change in the odd
estimate.
-/
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Continuum

set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}
    {r c e : ℝ}
local notation "OpH" => H →L[ℂ] H

open Compose SpatialInsertion
attribute [local instance] spinTopology

variable {g : Generators m} {Λ S : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {P : PointFamily m Λ} (q : Charges g P.grade)
    (T : SL2 → H ≃ₗᵢ[ℂ] H) (unit : ∀ v, T 1 v = v)
    (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (cov : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    {K u ρ L : ℝ} {n : Spatial}
    {v : ℂ} {I : Finset UniformGradient.Chart} {M R : ℝ} {d : ℕ}
    {W : ℕ → Ops D}
open UniformGradient

open Asymptotics Displace.Terms
local notation "lo" => 𝓝[>] (0:ℝ)


variable {z y : Z} {a : Λ} {ℓ : Fin 4 → Λ}
  {j : ℝ} {l : ℕ}

def pairPatch (q : Charges g P.grade) (hd : det z (perp z) = 1)
    (hy : det y (perp y) = 1) (l : ℕ) (B : ℝ → OpH) : Prop :=
  ∀ f : CompactTransfer, ∃ C : ℝ, 0 ≤ C ∧
    ∀ e, ∀ he : e ∈ Ioc (0:ℝ) 1, ∀ t, ∀ ht : t ∈ Ioc (0:ℝ) 1,
    let S := rayAlgebra q.physical hy
    let X := operatorTest m e (pullTest (zoom hd he.1 ht.1) f) (B e)
    let Q := S.cutQ q.cut he.1.le 0
    let R := S.cutBar q.cut he.1.le 0
    ‖Q*X-X*Q‖ ≤ C * (e^(l+1) * √e) * t^6 ∧
    ‖R*X-X*R‖ ≤ C * (e^(l+1) * √e) * t^6

include unit mul strong cov in
theorem variation_pair (loc : P.Local g q.positive t) (var : rawVariations P q)
    (hd : det z (perp z) = 1) (hz : direction z 0 = 1) (hy : det y (perp y) = 1)
    {X₁ : ℝ → H →L[ℂ] H} {r₀ : ℝ} {d₀ : ℕ}
    (h : X₁ ∈ Compose.localLimits g q.positive P T (rayAxis z) 2 r₀ d₀)
    (hq : actionWeight (fun u t => T (Compose.spinBoost u t)) (rayAxis z) j (rayOp q y).act)
    (hr : actionWeight (fun u t => T (Compose.spinBoost u t)) (rayAxis z) j (rayOp q y).dagger.act)
    (l : ℕ) (hl : (l:ℝ)+1/2 = 2+j) : pairPatch q hd hy l X₁ := by
  obtain ⟨W,M,hw,poly,wt,eq⟩ := local_limits_word g q.positive T h
  have hp := chiral_sequence g q.positive var y poly
  have hb := ray_bounds q hy hw
  have u := bracket_weight T (rayOp q y) hq hr wt
  have v := bracket_weight T (rayOp q y).dagger hr (by rw [Ops.involution]; exact hq) wt
  intro f
  obtain ⟨C,hC,h₁⟩ := narrow_word g q.positive T unit mul strong cov loc hz hd l
    hb.1 hp.1 (by rw [hl]; exact u) f
  obtain ⟨D₁,hD,h₂⟩ := narrow_word g q.positive T unit mul strong cov loc hz hd l
    hb.2 hp.2 (by rw [hl]; exact v) f
  refine ⟨max C D₁,hC.trans (le_max_left _ _),fun e he r hr => ?_⟩
  have e₀ := he.1
  have h₀ := test_variations q hy e₀ (pullTest (zoom hd e₀ hr.1) f) (ray_limits q hy hw e₀)
  dsimp only
  rw [eq e e₀,← h₀.1,← h₀.2]
  exact ⟨(h₁ e he r hr).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (by positivity)) (by positivity)),
    (h₂ e he r hr).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (by positivity)) (by positivity))⟩

include unit mul strong cov in
theorem point_pairs (loc : P.Local g q.positive t) (var : rawVariations P q)
    (law : dottedLaw q T) (p : Probe I) (even : P.parity a = false)
    (wt : spinWeight T (rayAxis p.spinor) 2 (P.point a)) :
    pairPatch q (companion p) (companion p) 2 (P.point a).block ∧
    pairPatch q (companion p) (companion_det (companion p)) 1 (P.point a).block := by
  have h := origin_local g q.positive T unit mul strong cov p even wt
  have a₀ := weyl_weights q T unit mul strong cov law p
  have a₁ := companion_weights q T unit mul strong cov law p
  exact ⟨variation_pair q T unit mul strong cov loc var (companion p) p.normalized.1 (companion p) h a₀.1 a₀.2 2 (by norm_num),
    variation_pair q T unit mul strong cov loc var (companion p) p.normalized.1 (companion_det (companion p)) h a₁.1 a₁.2 1 (by norm_num)⟩

#print axioms XuGap.EnergyUnits.variation_pair
#print axioms XuGap.EnergyUnits.point_pairs
end EnergyUnits
end XuGap
