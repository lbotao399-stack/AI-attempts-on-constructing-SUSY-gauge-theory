import EuclideanLimit

/-!
# Placing the scalar pair about its midpoint

The time separation is |x.1|. The spatial displacement x.2 runs from the
later insertion to the earlier one. Both external factors therefore have
the spatial argument -x.2/2. The cap on their time exponent is exact on
the external band.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient
open Continuum (PointFamily Motion Generators Sector Charges hookTests)

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500

def external_wave (x : FourMomentum) (d : ℝ) (p : FourMomentum) : ℂ :=
  (Real.exp (|x.1| / 2 * min d p.1) : ℂ) * translationWave (0,(-1/2:ℝ) • x.2) p

theorem external_bounded (x : FourMomentum) (d : ℝ) : BoundedSymbol (external_wave x d) := by
  apply BoundedSymbol.product _ (translationWave_bounded (0,(-1/2:ℝ) • x.2))
  refine ⟨by fun_prop,Real.exp (|x.1| / 2 * d),?_⟩
  intro p
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))

theorem external_zero (x : FourMomentum) {d : ℝ} (hd : 0 ≤ d) : external_wave x d 0 = 1 := by
  simp [external_wave,translationWave,timePhase,min_eq_right hd]

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z₀ : ContinuumSector J L ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {φ : V} (C : MultipletChart Z₀ F)

def ordered_pair (C : MultipletChart Z₀ F) (φ : V) (x : FourMomentum) (d e : ℝ) :=
  J.read (external_wave x d) * middle_product J (C.full φ) x d e *
    J.read (external_wave x d)

def separated_pair (C : MultipletChart Z₀ F) (φ : V) (x : FourMomentum) (d : ℝ) :=
  limUnder atTop (ordered_pair C φ x d)

theorem ordered_limit (s : PointScalar F φ) (x : FourMomentum) (hx : x.1 ≠ 0) (d : ℝ) :
    Tendsto (ordered_pair C φ x d) atTop (𝓝 (separated_pair C φ x d)) := by
  obtain ⟨B,h⟩ := scalar_product_limit C s x hx d
  have ha : Tendsto (ordered_pair C φ x d) atTop
      (𝓝 (J.read (external_wave x d) * B * J.read (external_wave x d))) :=
    (tendsto_const_nhds.mul h).mul tendsto_const_nhds
  rwa [separated_pair,ha.limUnder_eq]

theorem external_left (x : FourMomentum) {d : ℝ} (hd : 0 ≤ d) (y : H) :
    ⟪(Z₀.fields.vacuum:H),J.read (external_wave x d) y⟫_ℂ =
      ⟪(Z₀.fields.vacuum:H),y⟫_ℂ := by
  rw [← inner_conj_symm,J.starLaw (external_bounded x d),
    read_vacuum Z₀ (external_bounded x d).conjugate,external_zero x hd,star_one,
    one_smul,inner_conj_symm]

theorem ordered_vacuum (x : FourMomentum) {d : ℝ} (hd : 0 ≤ d) (e : ℝ) :
    ⟪(Z₀.fields.vacuum:H),ordered_pair C φ x d e Z₀.fields.vacuum⟫_ℂ =
      euclidean_pair C φ x e := by
  simp only [ordered_pair,middle_product,ContinuousLinearMap.mul_apply,external_left x hd,
    read_vacuum Z₀ (external_bounded x d),external_zero x hd,one_smul,J.cut_ground Z₀.ground hd]
  rw [← (J.cut_band d).hermitian,J.cut_ground Z₀.ground hd]
  rfl

variable {s : Sector J.resolution.smooth} {m : Motion s} {g : Generators m}
    {Λ : Type*} {P : PointFamily m Λ} (q : Charges g P.grade)

theorem separated_vacuum (same : q.physical = Z₀.fields.susy) (h : PointScalar F φ)
    (x : FourMomentum) (hx : x.1 ≠ 0) {d : ℝ} (hd : 0 ≤ d) :
    ⟪(Z₀.fields.vacuum:H),separated_pair C φ x d Z₀.fields.vacuum⟫_ℂ =
      (C.point φ Z₀.fields.vacuum Z₀.fields.vacuum)^2 := by
  have a : Continuous (fun B : H →L[ℂ] H => ⟪(Z₀.fields.vacuum:H),B Z₀.fields.vacuum⟫_ℂ) :=
    by fun_prop
  apply tendsto_nhds_unique ((a.tendsto _).comp (ordered_limit C h x hx d))
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with e he
  exact ((ordered_vacuum (φ := φ) C x hd e).trans
    (euclidean_value (P := P) q same C h x he)).symm

#print axioms XuGap.EnergyUnits.external_bounded
#print axioms XuGap.EnergyUnits.external_zero
#print axioms XuGap.EnergyUnits.ordered_limit
#print axioms XuGap.EnergyUnits.external_left
#print axioms XuGap.EnergyUnits.ordered_vacuum
#print axioms XuGap.EnergyUnits.separated_vacuum
end EnergyUnits
end XuGap
