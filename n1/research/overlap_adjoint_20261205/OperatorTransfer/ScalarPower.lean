import ScalarCut
import ShellCover
import LocalBounds.SiteWeights

/-!
# The centered scalar has energy power two

Only one common scalar identification, centering, and finitely
many null fields are needed. The angular partition is selected
before the energy and radius. The companion charge costs 2√e.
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
theorem scalar_patch (loc : P.Local g q.positive t) (p : Probe I)
    (h : testRelations t P q ℓ p.spinor p.w) (odd : P.parity (ℓ 1) = true)
    (wt : spinWeight T (rayAxis p.spinor) (3/2) (P.point (ℓ 1))) :
    annularPower m (P.point (ℓ 0)).block 2 p.test := by
  let f := quotient p.spinor p.test (probe_coordinate p)
  obtain ⟨K,hK,hf⟩ := profile f
  let C := kernelNorm f * singleCost P (ℓ 1) * K^((3:ℝ)/2)
  refine ⟨4*C,fun e he ρ hr => ?_⟩
  have hp := he.1
  obtain ⟨hs,hc⟩ := hf e ρ hp hr
  have h₀ : ‖operatorTest m e (atScale f e ρ) ((P.point (ℓ 1)).block e)‖ ≤
      C * (e^2 * √e) * (ρ * √ρ) :=
    single g q.positive T unit mul strong cov loc odd 1 (probe_axis p)
      (by norm_num; exact wt) _ he hr hK hs hc.le
  apply le_of_mul_le_mul_left _ (mul_pos hp hr)
  refine (scalar_division h (companion p) p.test (probe_coordinate p) hp hr).trans
    ((mul_le_mul_of_nonneg_left h₀ (by positivity)).trans_eq ?_)
  rw [show e^(2:ℝ) = e^2 by simp]
  calc
    _ = 4*C*(e^2 * (√e)^2)*ρ*√ρ := by ring
    _ = _ := by rw [Real.sq_sqrt hp.le]; ring

include unit mul strong cov in
theorem scalar_power (loc : P.Local g q.positive hookTests)
    (cyclic : (P.build g q.positive hookTests loc).HilbertCyclic)
    (rot : pointRotations M₀ R₀) (par : P.parity a = false)
    (hz : (P.point a).form s.Ω s.Ω = 0)
    (base : ∀ f : hookTests.compact,
      (P.read g q.positive hookTests a f).act = scalarTest M₀ encode v f)
    {k : ℕ} (p : Fin k → Probe I) (sum : ∀ x, ∑ i, (p i).test.f x = shell.f x)
    (fields : ∀ i, ∃ l : Fin 4 → Λ, compactFields (F := P) M₀ R₀ encode v l
      (companion (p i)) (p i).w ∧ P.parity (l 1) = true ∧
      spinWeight T (rayAxis (p i).spinor) (3/2) (P.point (l 1))) :
    (P.point a).block =O[lo] (fun E : ℝ => E^(2:ℝ)) := by
  apply sum_shells g q.positive T unit mul strong cov loc cyclic par hz
  refine pieces (fun i => (p i).test) sum ?_
  intro i
  obtain ⟨l,h,odd,wt⟩ := fields i
  apply same_power (scalar_patch q T unit mul strong cov loc (p i) (compact_descent rot h) odd wt)
  intro e he
  exact same_block g q.positive (t := hookTests) (P := P) (a := l 0) (b := a)
    (fun f => (h f).1.trans (base f).symm) he

#print axioms XuGap.EnergyUnits.scalar_patch
#print axioms XuGap.EnergyUnits.scalar_power
end EnergyUnits
end XuGap
