import BandTest

/-!
# From one neutral Wilson expansion to the actual physical readings

The data identify fields, charges and parity. The approximation is an
angular operator bound on separated products, before taking any finite
part. No vacuum entry of a product is an input.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient

set_option maxHeartbeats 560000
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

structure PairFields (C : MultipletChart Z₀ F) (φ one : V) (S : DottedSpin Y Z)
    (B : PeriodicComparison R M N m₀ ξ ξP) where
  orbit : PairOrbit G
  embed : Y →ₗ[ℂ] V
  separates : band_separation C embed
  e : Y
  unit : embed e = one
  i : E →ₗ[ℂ] Y
  j : W →ₗ[ℂ] Y
  even : ∀ x, SingleParity F false (embed (i x))
  odd : ∀ y, SingleParity F true (embed (j y))
  z : WeylPair
  nonzero : z ≠ 0
  dotted : ∀ y, embed (S.q y) = F.rightHook.q z (embed y)
  charge : ∀ y, i (R.b y) = S.q (j y)
  spin : ∀ x, (∀ g, R.act g x = x) → S.target (i x) = i x
  wilson : ∀ d : ℝ, 0 ≤ d → directional_error C φ R orbit d (ξ • J.cut d)
    ((chartRead C d).comp (embed.comp i)) B.d

variable (A : PairFields C φ one S B)

def PairFields.tests : Separated (BandTest H) Y := band_tests C A.embed A.separates

variable [MeasurableMul₂ G] [MeasurableInv G] [NormedSpace ℝ E] [NormedSpace ℝ D]

omit [NormedSpace ℝ D] [FiniteDimensional ℂ D] in
theorem PairFields.estimates (s : PointScalar F φ) {d : ℝ} (hd : 0 ≤ d) :
    (∀ᶠ t in atTop, Integrable (angular_pair C φ d t) direction_law) ∧
    Tendsto (fun t => angular_mean C φ d t -
      (ξ • J.cut d + C.full (A.embed (A.i (R.average (B.d t)))) d)) atTop (𝓝 0) := by
  have h := directional_limit R A.orbit d (ξ • J.cut d)
    ((chartRead C d).comp (A.embed.comp A.i)) B.d s (A.wilson d hd)
  exact h

omit [NormedSpace ℝ D] [FiniteDimensional ℂ D] in
theorem PairFields.error (s : PointScalar F φ) (k : ScalarIdentity F one)
    (hn : C.normalizedUnit one) :
    mean_error (T := A.tests) B A.e A.i (pair_test C φ) := by
  intro j
  have h := (j.probe false).continuous.continuousAt.tendsto.comp (A.estimates s j.nonneg).2
  rw [map_zero] at h
  apply h.congr'
  filter_upwards with t
  have hu : SingleParity F false (A.embed A.e) := A.unit.symm ▸ k.even
  change j.probe false (_ - _) =
    pair_test C φ j t - band_eval C A.embed j (ξ • A.e + A.i (R.average (B.d t)))
  rw [map_sub,map_add (band_eval C A.embed j),map_smul (band_eval C A.embed j),even_eval C A.embed j hu,even_eval C A.embed j (A.even _),
    A.unit,C.unit_band k hn,map_add,map_smul]
  rfl

def PairFields.data (s : PointScalar F φ) (k : ScalarIdentity F one) (hn : C.normalizedUnit one) :
    NeutralData B S A.tests where
  one := A.e
  even := A.i
  odd := A.j
  a := pair_test C φ
  error := A.error s k hn
  charge := A.charge
  spin := A.spin

#print axioms XuGap.EnergyUnits.PairFields.estimates
#print axioms XuGap.EnergyUnits.PairFields.error
end EnergyUnits
end XuGap
