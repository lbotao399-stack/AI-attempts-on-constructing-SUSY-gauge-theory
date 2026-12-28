import NullPower
import SixProducts

/-!
# Powers of the centered scalar and the two odd fields

The scalar shell estimate is summed with its constant removed
by cyclicity. All off-diagonal dotted entries are then recovered
at the compact test level before the point limit is taken.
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

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {M₀ : PointMultiplet q.physical V τ} {R₀ : SU2 →* (V ≃ₗ[ℂ] V)}
    {encode : Hook.S → τ} {ℓ : Fin 4 → Λ} {a : Λ}


include unit mul strong cov in
theorem first_three (loc : P.Local g q.positive hookTests)
    (cyclic : (P.build g q.positive hookTests loc).HilbertCyclic)
    (rot : pointRotations M₀ R₀) (fields : ∀ L : Finset UniformGradient.Chart, Covered L → ∀ p : Probe L, ∃ l : Fin 4 → Λ,
      compactFields (F := P) M₀ R₀ encode v l (companion p) p.w ∧ P.parity (l 1) = true ∧
      spinWeight T (rayAxis p.spinor) (3/2) (P.point (l 1)))
    (hI : Covered I) (p : Probe I)
    (h : compactFields (F := P) M₀ R₀ encode v ℓ (companion p) p.w)
    (par : P.parity (ℓ 0) = false) (hz : (P.point (ℓ 0)).form s.Ω s.Ω = 0) :
    (P.point (ℓ 0)).block =O[lo] (fun E : ℝ => E^(2:ℝ)) ∧
    (P.point (ℓ 1)).block =O[lo] (fun E : ℝ => E^((5:ℝ)/2)) ∧
    (P.point (ℓ 2)).block =O[lo] (fun E : ℝ => E^((5:ℝ)/2)) := by
  obtain ⟨k,r,hr⟩ := scalar_probes hI
  have hs := scalar_power q T unit mul strong cov loc cyclic rot par hz
    (encode := encode) (v := v) (fun f => (h f).1) r hr (fun i => fields _ hI (r i))
  have h₀ := power_of_point g q.positive (P := P) (a := ℓ 0)
    (X := scalarTest M₀ encode v) (fun f => (h f).1) hs
  have hn := null_power q T unit mul strong cov loc fields
  have hp : p.spinor ≠ 0 := by
    intro eq
    have hi := companion p
    simp [eq,det] at hi
  refine ⟨hs,?_,?_⟩
  · exact point_of_power g q.positive (P := P) (a := ℓ 1) (fun f => (h f).2.1) (hn _ hp)
  · have ho := offset_power M₀ encode h₀
      (fun c => hn (1,c) (by simp)) p.w p.spinor
    exact point_of_power g q.positive (P := P) (a := ℓ 2) (fun f => (h f).2.2.1) ho

#print axioms XuGap.EnergyUnits.first_three
end EnergyUnits
end XuGap
