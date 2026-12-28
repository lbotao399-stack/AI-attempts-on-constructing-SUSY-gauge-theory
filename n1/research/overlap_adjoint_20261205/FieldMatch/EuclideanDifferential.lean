import VelocitySamples

/-!
# Full Euclidean displacement of the null descendant

The common differential acts on any tangent vector. In particular it
can be pulled back along an arc of fixed radius in the upper hemisphere.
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


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def displacement_form (f : Momentum → Op H) : FourMomentum →L[ℝ] Op H :=
  real_samples (euclidean_velocity f)

theorem form_sum {f g k : Momentum → Op H}
    (P Q : Op H →L[ℂ] Op H) (eq : ∀ w, f w = P (g w) + Q (k w)) (y : FourMomentum) :
    displacement_form f y = P (displacement_form g y) + Q (displacement_form k y) := by
  simp only [displacement_form,samples_apply,map_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Complex.coe_smul,← Complex.coe_smul,← Complex.coe_smul,map_smul,map_smul,← smul_add]
  simp only [euclidean_velocity,eq,map_sub,map_smul,smul_add,smul_sub]
  abel

variable {V τ : Type} [AddCommGroup V] [Module ℂ V] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z₀ : ContinuumSector J L ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {φ : V} (C : MultipletChart Z₀ F) {d : ℝ} {x : FourMomentum}

omit [CompleteSpace H] in
theorem form_continuous {f : FourMomentum → Momentum → Op H}
    (h : ∀ w, ContinuousAt (fun z => f z w) x) :
    ContinuousAt (fun z => displacement_form (f z)) x := by
  apply samples_continuous
  intro j
  exact (continuousAt_const.smul (h _)).sub (continuousAt_const.smul (h _))

theorem change_continuous (φ : V) (u : WeylPair) (d : ℝ) (hx : 0 < x.1) :
    ContinuousAt (fun x => displacement_form (site_change F (sep_order C x d) φ u)) x := by
  apply form_continuous
  intro w
  exact ((continuous_sep C _ _ d hx).sub (continuous_sep C _ _ d hx)).add
    ((continuous_sep C _ _ d hx).sub (continuous_sep C _ _ d hx))

theorem N_continuous (φ : V) (u : WeylPair) (d : ℝ) (hx : 0 < x.1) :
    ContinuousAt (fun x => displacement_form (site_N F (sep_order C x d) φ u)) x := by
  apply form_continuous
  intro w
  exact (continuous_sep C _ _ d hx).sub (continuous_sep C _ _ d hx)

theorem M_continuous (φ : V) (u z : WeylPair) (B : V) (d : ℝ) (hx : 0 < x.1) :
    ContinuousAt (fun x => displacement_form (site_M F (sep_order C x d) φ u z B)) x := by
  apply form_continuous
  intro w
  exact ((continuous_sep C _ _ d hx).sub (continuous_sep C _ _ d hx)).add
    ((continuous_sep C _ _ d hx).add (continuous_sep C _ _ d hx))

theorem mixed_differential (φ : V) (u : WeylPair) (hd : 0 ≤ d) (hx : 0 < x.1) :
    HasFDerivAt (fun y => separated_mixed C (F.rayCurrent u) φ y d)
      (displacement_form (site_change F (sep_order C x d) φ u)) x := by
  apply continuous_lines _ _ (change_continuous C φ u d hx)
  have h : ∀ᶠ y : FourMomentum in 𝓝 x, 0 < y.1 :=
    continuous_fst.continuousAt.eventually (lt_mem_nhds hx)
  filter_upwards [h] with y hy
  intro v
  have eq : displacement_form (site_change F (sep_order C y d) φ u) v =
      euclidean_velocity (site_change F (sep_order C y d) φ u) v :=
    samples_exact (wick_linear (change_linear C φ u hy.ne' d)) v
  rw [eq]
  exact mixed_derivative C φ u y v hy hd

variable {s : Sector J.resolution.smooth} {m : Motion s} {g : Generators m}
    {Λ : Type*} {P : PointFamily m Λ} (q : Charges g P.grade)
    {u z : WeylPair} {B : V}

theorem path_displacement (same : q.physical = Z₀.fields.susy)
    (h : PointScalar F φ) (det : (conj u) 0 * z 1 - (conj u) 1 * z 0 = 1)
    (a : SpecialCurl F (conj u) z B) (hd : 0 ≤ d)
    {c : ℝ → FourMomentum} {t : ℝ} {y : FourMomentum} (hc : HasDerivAt c y t) (ht : 0 < (c t).1) :
    HasDerivAt (fun r => separated_mixed C (F.rayCurrent u) φ (c r) d)
      (bandTranslate (J.rayMoment d u)
        (displacement_form (site_N F (sep_order C (c t) d) φ u) y) +
      bandAct (Z₀.spinBandBar d (conj z)) false
        (displacement_form (site_M F (sep_order C (c t) d) φ u z B) y)) t := by
  have e := (mixed_differential C φ u hd ht).comp_hasDerivAt t hc
  rw [form_sum _ _ (fun w => separated_displacement (P := P) C q same h det a w _ ht.ne' hd)] at e
  exact e

#print axioms XuGap.EnergyUnits.form_sum
#print axioms XuGap.EnergyUnits.form_continuous
#print axioms XuGap.EnergyUnits.change_continuous
#print axioms XuGap.EnergyUnits.N_continuous
#print axioms XuGap.EnergyUnits.M_continuous
#print axioms XuGap.EnergyUnits.mixed_differential
#print axioms XuGap.EnergyUnits.path_displacement
end EnergyUnits
end XuGap
