import SelectedSector.RayFloor
import SelectedSector.ChargeSquare
import Mathlib.Algebra.QuadraticDiscriminant

/-! A quantitative separation for every nonzero real supercharge on
the common smooth domain. The energy factor is necessary in a
boosted frame. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 2400000


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} {d e : ℝ}
variable {ι L : Type} [Group L] [TopologicalSpace L] [CompleteSpace H]
    (Z : ContinuumSector S L ι)

omit [CompleteSpace H] in
theorem orthogonal_square (S : JointSpectrum H) (x : H) :
    (⟪x,x - S.cut 0 x⟫_ℂ).re = ‖x - S.cut 0 x‖^2 := by
  have h : ⟪x - S.cut 0 x,x - S.cut 0 x⟫_ℂ = ⟪x,x - S.cut 0 x⟫_ℂ := by
    rw [inner_sub_left,(S.cut_band 0).hermitian,map_sub,(S.cut_band 0).idem,sub_self,
      inner_zero_right,sub_zero]
  rw [←h]
  exact inner_self_eq_norm_sq (𝕜:=ℂ) _

theorem core_floor (hm : ∀ p ∈ jointSupport S.μ, p = 0 ∨ d^2 ≤ p.1^2 - ‖p.2‖^2)
    (u : WeylPair) (v : S.resolution.smooth) (t : ℝ) :
    spinRay u 0 * (2*t*d) * ‖(v:H) - S.cut 0 v‖^2 ≤
      ‖Z.coreQ u v + Z.coreBar u v‖^2 +
      spinRay u 0 * t^2 * (⟪v,Z.fields.susy.P 0 v⟫_ℂ).re := by
  let x : H := ((Z.coreQ u v + Z.coreBar u v : S.resolution.smooth):H)
  let y : H := Z.fields.susy.P 0 v
  have h (n : ℕ) : spinRay u 0 * (2*t*d) * (⟪(v:H),S.cut n v - S.cut 0 v⟫_ℂ).re ≤
      ‖S.cut n x‖^2 + spinRay u 0 * t^2 * (⟪(v:H),S.cut n y⟫_ℂ).re := by
    have h0 := Nat.cast_nonneg (α:=ℝ) n
    have he := ray_floor hm h0 u t (v:H)
    rw [ray_cost Z h0,←(Z.generators 0).energy _ h0 v] at he
    unfold x y
    rw [real_charge_cut Z h0]
    exact he
  have a := (tendsto_const_nhds (x:=(v:H))).inner (𝕜:=ℂ)
    ((S.cut_tendsto (v:H)).sub_const (S.cut 0 v))
  have b := (tendsto_const_nhds (x:=(v:H))).inner (𝕜:=ℂ) (S.cut_tendsto y)
  have hv := le_of_tendsto_of_tendsto'
    ((Complex.continuous_re.continuousAt.tendsto.comp a).const_mul (spinRay u 0 * (2*t*d)))
    (((S.cut_tendsto x).norm.pow 2).add
      ((Complex.continuous_re.continuousAt.tendsto.comp b).const_mul (spinRay u 0 * t^2))) h
  rw [orthogonal_square] at hv
  exact hv

theorem floor_discriminant {a b c d r : ℝ} (ha : 0 < a)
    (h : ∀ t : ℝ, a * (2*t*d) * r^2 ≤ b + a * t^2 * c) :
    a * d^2 * r^4 ≤ b * c := by
  have hd := discrim_le_zero (a:=a*c) (b:=-2*a*d*r^2) (c:=b) fun t => by
    linarith only [h t]
  unfold discrim at hd
  apply (mul_le_mul_left ha).mp
  linarith only [hd]

theorem charge_floor (hm : ∀ p ∈ jointSupport S.μ, p = 0 ∨ d^2 ≤ p.1^2 - ‖p.2‖^2)
    {u : WeylPair} (hu : u ≠ 0) (v : S.resolution.smooth) :
    spinRay u 0 * d^2 * ‖(v:H) - S.cut 0 v‖^4 ≤
      ‖Z.coreQ u v + Z.coreBar u v‖^2 * (⟪v,Z.fields.susy.P 0 v⟫_ℂ).re :=
  floor_discriminant (spinRay_pos hu) (core_floor Z hm u v)

#print axioms XuGap.SelectedSector.orthogonal_square
#print axioms XuGap.SelectedSector.core_floor
#print axioms XuGap.SelectedSector.floor_discriminant
#print axioms XuGap.SelectedSector.charge_floor
end XuGap.SelectedSector
