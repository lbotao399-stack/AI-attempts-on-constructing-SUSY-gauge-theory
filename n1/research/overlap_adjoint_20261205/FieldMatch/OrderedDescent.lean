import MixedPair
import PolarMoment

/-!
# The separated first descent on the physical continuum space

The mixed product is exactly the ordered sum with a single insertion
of Xu's one-form. Remove the internal energy cutoff before averaging.
No separated descent identity for a product is assumed.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Continuum (PointFamily Motion Generators Sector Charges)

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5500

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z₀ : ContinuumSector J L ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {φ : V} (C : MultipletChart Z₀ F) {d e : ℝ}

theorem square_expansion (v : V) (x : FourMomentum) (d e : ℝ) :
    ordered_pair C v x d e = end_left J x d *
      (C.full v e * J.read (euclidean_wave x) * C.full v e) * end_right J x d := by
  simp only [ordered_pair,middle_product,end_left,end_right,mul_assoc]

theorem mixed_expansion (v w : V) (x : FourMomentum) (d e : ℝ) :
    ordered_mixed C v w x d e = end_left J x d *
      (C.full v e * J.read (euclidean_wave x) * C.full w e +
        C.full w e * J.read (euclidean_wave x) * C.full v e) * end_right J x d := by
  simp only [ordered_mixed,square_expansion,map_add,Pi.add_apply,mul_add,add_mul]
  abel

variable {s : Sector J.resolution.smooth} {m : Motion s} {g : Generators m}
    {Λ : Type*} {P : PointFamily m Λ} (q : Charges g P.grade)
    {y z : WeylPair}

theorem ordered_descent (same : q.physical = Z₀.fields.susy)
    (h : PointScalar F φ) (det : y 0 * z 1 - y 1 * z 0 = 1) (i : Fin 2)
    (x : FourMomentum) (hd : 0 ≤ d) (he : d ≤ e) :
    bandAct (Z₀.spinBandBar d (conj z)) true (ordered_mixed C (F.polarA y i y) φ x d e) =
      bandTranslate (polar_moment J i y d) (ordered_pair C φ x d e) := by
  have a := dotted_generator (P := P) q same z
  have b := moment_generator J i y
  obtain ⟨l,r⟩ := a.ends hd he x
  obtain ⟨l',r'⟩ := b.ends hd he x
  have k := hd.trans he
  rw [mixed_expansion,square_expansion,variation_ends l r,derivative_ends l' r',
    middle_descent (column_descent C h k det i) (polar_commute C h k z)
      (a.borel k (euclidean_bounded x)) (b.borel k (euclidean_bounded x))]

theorem separated_descent (same : q.physical = Z₀.fields.susy)
    (h : PointScalar F φ) (det : y 0 * z 1 - y 1 * z 0 = 1) (i : Fin 2)
    (x : FourMomentum) (hx : x.1 ≠ 0) (hd : 0 ≤ d) :
    bandAct (Z₀.spinBandBar d (conj z)) true (separated_mixed C (F.polarA y i y) φ x d) =
      bandTranslate (polar_moment J i y d) (separated_pair C φ x d) := by
  have a := (bandAct (Z₀.spinBandBar d (conj z)) true).continuous.continuousAt.tendsto.comp
    (mixed_limit C (F.polarA y i y) φ x hx d)
  have b := (bandTranslate (polar_moment J i y d)).continuous.continuousAt.tendsto.comp
    (ordered_limit C h x hx d)
  exact tendsto_nhds_unique (a.congr' ((eventually_ge_atTop d).mono fun _ he =>
    ordered_descent (P := P) C q same h det i x hd he)) b

def descendant_mean (C : MultipletChart Z₀ F) (φ : V) (y : WeylPair)
    (i : Fin 2) (d t : ℝ) :=
  ∫ a, angular_mixed C (F.polarA y i y) φ d t a ∂direction_law

theorem mean_descent (same : q.physical = Z₀.fields.susy)
    (h : PointScalar F φ) (det : y 0 * z 1 - y 1 * z 0 = 1) (i : Fin 2)
    (t : ℝ) (hd : 0 ≤ d)
    (hm : Integrable (angular_mixed C (F.polarA y i y) φ d t) direction_law)
    (hs : Integrable (angular_pair C φ d t) direction_law) :
    bandAct (Z₀.spinBandBar d (conj z)) true (descendant_mean C φ y i d t) =
      bandTranslate (polar_moment J i y d) (angular_mean C φ d t) := by
  unfold descendant_mean angular_mean
  rw [← ContinuousLinearMap.integral_comp_comm _ hm,← ContinuousLinearMap.integral_comp_comm _ hs]
  apply integral_congr_ae
  filter_upwards [time_separation t] with a ha
  exact separated_descent (P := P) C q same h det i (pair_position t a) ha hd

#print axioms XuGap.EnergyUnits.square_expansion
#print axioms XuGap.EnergyUnits.mixed_expansion
#print axioms XuGap.EnergyUnits.ordered_descent
#print axioms XuGap.EnergyUnits.separated_descent
#print axioms XuGap.EnergyUnits.mean_descent
end EnergyUnits
end XuGap
