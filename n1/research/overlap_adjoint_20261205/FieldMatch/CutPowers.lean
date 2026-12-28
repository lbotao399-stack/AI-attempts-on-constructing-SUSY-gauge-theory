import CompactOrigin

/-!
# Transfer of a strict point estimate to the original energy cut

Uniqueness of cuts uses the common Hamiltonian on the smooth domain.
No equality of compressed points or energy estimates is used as a matching condition.
-/
noncomputable section
open MeasureTheory Filter Topology Asymptotics Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Compose
open Continuum (PointFamily Motion Generators Sector Charges hookTests)

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 175000
set_option maxRecDepth 4900

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z : ContinuumSector J L ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}
    {s : Sector J.resolution.smooth} {m : Motion s} {g : Generators m}
    {Λ : Type*} {P : PointFamily m Λ} (q : Charges g P.grade)
    {a : Λ} {e : ℝ} {p : Bool} {w : V} {Δ : ℝ}

theorem shared_cut (same : q.physical = Z.fields.susy) (he : 0 ≤ e) :
    s.cut.core he = (J.input e).includeBand := by
  have h := q.cut
  rw [same] at h
  have t := cut_unique h Z.energy he
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change s.P e x = J.cut e x
  rw [t]

def compactMatch (C : MultipletChart Z F) (p : Bool) (w : V) (a : Λ) : Prop :=
  ∀ f : SpaceTest, ∀ hf : HasCompactSupport ⇑f,
    C.readTest p f w = (P.read g q.positive hookTests a (realTest f hf Complex.reCLM)).act +
      Complex.I • (P.read g q.positive hookTests a (realTest f hf Complex.imCLM)).act

theorem band_match (same : q.physical = Z.fields.susy)
    (test : compactMatch q C p w a) (par : SingleParity F p w) (he : 0 < e) :
    (P.point a).block e = C.full w e := by
  rw [C.single par]
  have h := C.weak e p w
  rw [← shared_cut q same he.le] at h
  exact compact_block q he h test

theorem power_of_compact (same : q.physical = Z.fields.susy)
    (test : compactMatch q C p w a) (low : LowComponent C p w Δ) :
    (P.point a).block =O[𝓝[>] (0:ℝ)] (fun E : ℝ => E^Δ) := by
  obtain ⟨K,hK⟩ := low.low
  refine IsBigO.of_bound K ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with E he
  rw [band_match q same test low.parity.1 he.1,Real.norm_of_nonneg (Real.rpow_nonneg he.1.le _)]
  exact hK E he.1 he.2

#print axioms XuGap.EnergyUnits.shared_cut
#print axioms XuGap.EnergyUnits.band_match
#print axioms XuGap.EnergyUnits.power_of_compact
end EnergyUnits
end XuGap
