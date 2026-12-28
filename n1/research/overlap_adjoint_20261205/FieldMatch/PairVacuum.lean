import PairFields

/-!
# The physical vacuum probe is derived

The separated product has the same vacuum matrix element at almost
every direction of every nonzero radius. Integrability is only needed
for the short-distance regime in which the Wilson bound holds.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient
open Continuum (PointFamily Motion Generators Sector Charges)

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z₀ : ContinuumSector J L ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {φ one : V} {C : MultipletChart Z₀ F}
    {Y : Type} [AddCommGroup Y] [Module ℂ Y] {S : DottedSpin Y Z}
    {G E D W I K : Type} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    [AddCommGroup W] [Module ℂ W] {P : Separated I E} {Q : Separated K D}
    {M : MovingProbes P (atTop : Filter ℝ)} {N : MovingProbes Q (atTop : Filter ℝ)}
    {R : NeutralRing G E D W} {m₀ : E →ₗ[ℂ] ℂ} {ξ ξP : ℂ}
    {B : PeriodicComparison R M N m₀ ξ ξP}


variable [MeasurableMul₂ G] [MeasurableInv G] [NormedSpace ℝ E] [NormedSpace ℝ D]
    {s : Sector J.resolution.smooth} {m : Motion s} {g : Generators m}
    {Λ : Type*} {Ψ : PointFamily m Λ} (q : Charges g Ψ.grade)
    (A : PairFields C φ one S B) (same : q.physical = Z₀.fields.susy)
    (h : PointScalar F φ)

include same h in
omit [NormedSpace ℝ D] [FiniteDimensional ℂ D] in
theorem PairFields.vacuum_value (A : PairFields C φ one S B) {d : ℝ} (hd : 0 ≤ d) :
    ∀ᶠ t in atTop, ⟪(Z₀.fields.vacuum:H),angular_mean C φ d t Z₀.fields.vacuum⟫_ℂ =
      (C.point φ Z₀.fields.vacuum Z₀.fields.vacuum)^2 := by
  letI := direction_prob
  let f := (innerSL ℂ (Z₀.fields.vacuum:H)).comp
    (ContinuousLinearMap.apply ℂ H (Z₀.fields.vacuum:H))
  filter_upwards [(A.estimates h hd).1] with t ht
  change f (∫ w, angular_pair C φ d t w ∂direction_law) = _
  rw [← f.integral_comp_comm ht]
  let v := (C.point φ Z₀.fields.vacuum Z₀.fields.vacuum)^2
  have eq : (fun w => f (angular_pair C φ d t w)) =ᵐ[direction_law] fun _ => v := by
    filter_upwards [time_separation t] with w hw
    exact separated_vacuum (P := Ψ) C q same h (pair_position t w) hw hd
  rw [integral_congr_ae eq]
  simp [v]

include same h in
omit [NormedSpace ℝ D] [FiniteDimensional ℂ D] in
theorem PairFields.vacuum_test (A : PairFields C φ one S B) :
    EnergyUnits.vacuum_test C φ direction_law pair_position (pair_test C φ (vacuum_band Z₀)) := by
  letI := direction_prob
  apply tendsto_const_nhds.congr'
  filter_upwards [PairFields.vacuum_value (Ψ := Ψ) q same h A (le_refl 0)] with t ht
  have e (w : Momentum) := (euclidean_limit (P := Ψ) q same C h (pair_position t w)).limUnder_eq
  simp_rw [e]
  simpa using (sub_eq_zero.mpr (show pair_test C φ (vacuum_band Z₀) t = _ from ht)).symm

def PairFields.observer (A : PairFields C φ one S B) (same : q.physical = Z₀.fields.susy)
    (h : PointScalar F φ) (k : ScalarIdentity F one) (hn : C.normalizedUnit one) :
    VacuumMatch C φ one S A.tests (A.data h k hn).a (A.data h k hn).one where
  pos := vacuum_band Z₀
  embed := A.embed
  unit := A.unit
  ev := vacuum_band_eval C A.embed
  z := A.z
  charge := A.dotted
  Ω := Momentum
  space := inferInstance
  μ := direction_law
  prob := direction_prob
  displacement := pair_position
  pair := PairFields.vacuum_test (Ψ := Ψ) q same h A

#print axioms XuGap.EnergyUnits.PairFields.vacuum_value
#print axioms XuGap.EnergyUnits.PairFields.vacuum_test
end EnergyUnits
end XuGap
