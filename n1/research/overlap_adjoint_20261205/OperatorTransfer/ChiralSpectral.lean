import ChiralProjection
import LocalBounds.Kinematics

/-!
# Chiral spectral matrix elements

A bounded operation commuting with each cut dotted charge retains
chirality in the cut limit. Apply this to the joint projections
of the given translations.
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


open Compose
open scoped InnerProduct
variable {g : Generators m} {φ : Grading s} (q : Charges g φ)
    {x y : D} {a b : H} {A B : Ops D}

open Spectral
open scoped ENNReal
attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul
variable (T : SL2 → H ≃ₗᵢ[ℂ] H) (unit : ∀ v, T 1 v = v)
    (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))


theorem chiral_insert (hx : x ∈ chiralCore q) (hy : ∀ i, q.physical.Q i y = 0)
    (R : OpH) (h : ∀ e, ∀ he : 0 ≤ e, ∀ i, Commute R (q.physical.cutBar q.cut he i)) :
    ⟪(y:H),R x⟫_ℂ = ⟪y,s.Ω⟫_ℂ * ⟪(s.Ω:H),R x⟫_ℂ := by
  have hc (n : ℕ) : s.cut.core (Nat.cast_nonneg n) (R x) ∈ chiralCore q := by
    rw [chiral_iff]
    intro i
    apply Subtype.ext
    have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
    change q.physical.cutBar q.cut hn i (R x) = 0
    rw [← ContinuousLinearMap.mul_apply,← (h n hn i).eq,
      ContinuousLinearMap.mul_apply,chiral_cut q hn hx,map_zero]
  have ht := s.exhaust (R x)
  exact tendsto_nhds_unique_of_eventuallyEq (tendsto_const_nhds.inner ht)
    ((tendsto_const_nhds.inner ht).const_mul _) (Eventually.of_forall fun n => chiral_factor q (hc n) hy)

theorem vacuum_off {X : Type} [MeasurableSpace X] {η : Measure X} (S : Model H η)
    (hv : ∀ u, S.U u s.Ω = (s.Ω:H)) {K : Set Four} (hk : MeasurableSet K)
    (h : 0 ∉ K) : S.proj K s.Ω = 0 := by
  have hg : S.μ s.Ω K = 0 := by
    rw [S.vacuum_measure hv,Measure.smul_apply,Measure.dirac_apply' _ hk]
    simp [h]
  rw [S.mass s.Ω hk,ENNReal.ofReal_eq_zero] at hg
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (S.proj K s.Ω)])

theorem vacuum_on {X : Type} [MeasurableSpace X] {η : Measure X} (S : Model H η)
    (hv : ∀ u, S.U u s.Ω = (s.Ω:H)) {K : Set Four} (hk : MeasurableSet K)
    (h : 0 ∈ K) : S.proj K s.Ω = (s.Ω:H) := by
  have hz := vacuum_off S hv (MeasurableSet.univ.diff hk) (fun hn => hn.2 h)
  rw [S.diff MeasurableSet.univ hk (subset_univ _),S.proj_univ,sub_eq_zero] at hz
  exact hz.symm

include unit mul strong motion in
theorem chiral_projection (hx : x ∈ chiralCore q) (hy : ∀ i, q.physical.Q i y = 0)
    {K : Set Four} (hk : MeasurableSet K) [Decidable ((0:Four) ∈ K)] :
    ⟪(y:H),physicalProj m K x⟫_ℂ =
      if 0 ∈ K then ⟪y,s.Ω⟫_ℂ * ⟪s.Ω,x⟫_ℂ else 0 := by
  obtain ⟨X,ms,η,S,action⟩ := charged_model q
  have hv (u) : S.U u s.Ω = (s.Ω:H) := by
    simpa only [action,neg_neg] using ground_fixed g (-u)
  let B := spinBoosts action T unit mul strong motion
  rw [chiral_insert q hx hy _ (fun _ he i => (physical_proj_charge q B action hk he i).2),
    physical_projection action hk,← S.hermitian hk]
  split
  · rename_i h
    rw [vacuum_on S hv hk h]
    rfl
  · rename_i h
    rw [vacuum_off S hv hk h,inner_zero_left,mul_zero]

#print axioms XuGap.EnergyUnits.chiral_insert
#print axioms XuGap.EnergyUnits.vacuum_off
#print axioms XuGap.EnergyUnits.vacuum_on
#print axioms XuGap.EnergyUnits.chiral_projection
end EnergyUnits
end XuGap
