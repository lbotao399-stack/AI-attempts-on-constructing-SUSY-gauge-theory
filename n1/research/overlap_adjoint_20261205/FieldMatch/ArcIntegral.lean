import SphereCoverage
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integrating the physical displacement before taking any finite part

For each real radius parameter the arc stays at strictly positive
Euclidean time. Both integrals exist in the norm of the external
cut. Neither a boundary value nor a differentiated asymptotic
expansion occurs in the argument.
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
    {φ : V} (C : MultipletChart Z₀ F) {d e : ℝ}

variable (b : SphereArc) (t : ℝ)

def arc_N (C : MultipletChart Z₀ F) (φ : V) (u : WeylPair)
    (d : ℝ) (b : SphereArc) (t s : ℝ) :=
  displacement_form (site_N F (sep_order C (b.point t s) d) φ u) (b.velocity t s)

def arc_M (C : MultipletChart Z₀ F) (φ : V) (u z : WeylPair) (B : V)
    (d : ℝ) (b : SphereArc) (t s : ℝ) :=
  displacement_form (site_M F (sep_order C (b.point t s) d) φ u z B) (b.velocity t s)

theorem form_integrable (f : FourMomentum → FourMomentum →L[ℝ] Op H)
    (h : ∀ x : FourMomentum, 0 < x.1 → ContinuousAt f x) :
    IntervalIntegrable (fun s => f (b.point t s) (b.velocity t s)) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  intro s hs
  have c := (h _ (b.positive t hs)).comp (b.derivative t hs).continuousAt
  have e : Continuous (fun p : (FourMomentum →L[ℝ] Op H) × FourMomentum => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (e.continuousAt.comp (c.prodMk_nhds (b.continuous_speed t hs))).continuousWithinAt

theorem N_integrable (φ : V) (u : WeylPair) (d : ℝ) :
    IntervalIntegrable (arc_N C φ u d b t) volume 0 1 :=
  form_integrable b t (fun x => displacement_form (site_N F (sep_order C x d) φ u))
    (fun _ hx => N_continuous C φ u d hx)

theorem M_integrable (φ : V) (u z : WeylPair) (B : V) (d : ℝ) :
    IntervalIntegrable (arc_M C φ u z B d b t) volume 0 1 :=
  form_integrable b t (fun x => displacement_form (site_M F (sep_order C x d) φ u z B))
    (fun _ hx => M_continuous C φ u z B d hx)

variable {s : Sector J.resolution.smooth} {m : Motion s} {g : Generators m}
    {Λ : Type*} {P : PointFamily m Λ} (q : Charges g P.grade)
    {u z : WeylPair} {B : V}

theorem arc_displacement (same : q.physical = Z₀.fields.susy)
    (h : PointScalar F φ) (det : (conj u) 0 * z 1 - (conj u) 1 * z 0 = 1)
    (a : SpecialCurl F (conj u) z B) (hd : 0 ≤ d) :
    separated_mixed C (F.rayCurrent u) φ (b.point t 1) d -
      separated_mixed C (F.rayCurrent u) φ (b.point t 0) d =
    bandTranslate (J.rayMoment d u) (∫ s in (0:ℝ)..1, arc_N C φ u d b t s) +
      bandAct (Z₀.spinBandBar d (conj z)) false
        (∫ s in (0:ℝ)..1, arc_M C φ u z B d b t s) := by
  let P₀ := bandTranslate (J.rayMoment d u)
  let Q₀ := bandAct (Z₀.spinBandBar d (conj z)) false
  have ni := N_integrable C b t φ u d
  have mi := M_integrable C b t φ u z B d
  have np : IntervalIntegrable (fun s => P₀ (arc_N C φ u d b t s)) volume 0 1 :=
    ⟨P₀.integrable_comp ni.1,P₀.integrable_comp ni.2⟩
  have mq : IntervalIntegrable (fun s => Q₀ (arc_M C φ u z B d b t s)) volume 0 1 :=
    ⟨Q₀.integrable_comp mi.1,Q₀.integrable_comp mi.2⟩
  rw [← P₀.intervalIntegral_comp_comm ni,← Q₀.intervalIntegral_comp_comm mi,
    ← intervalIntegral.integral_add np mq]
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => separated_mixed C (F.rayCurrent u) φ (b.point t s) d) _ (np.add mq)
  rw [uIcc_of_le zero_le_one]
  exact fun s hs => path_displacement (P := P) C q same h det a hd
    (b.derivative t hs) (b.positive t hs)

#print axioms XuGap.EnergyUnits.form_integrable
#print axioms XuGap.EnergyUnits.N_integrable
#print axioms XuGap.EnergyUnits.M_integrable
#print axioms XuGap.EnergyUnits.arc_displacement
end EnergyUnits
end XuGap
