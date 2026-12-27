import XuGap.BallAngles

/-!
# Centered low-transfer limit and exact removal of the time average
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {N S : Module.End ℂ D} {Γ Q A B : Module.End ℂ D} {G : Superalgebra D}
    {P : ℝ → H →L[ℂ] H} {e : ℝ} {z : ℂ} {r : EnergyCut (G.P 0) P} {he : 0 < e}
    [CompleteSpace H] {R : ℝ} {f : ContDiffBump (0 : ℝ)}
    (a : BallFamily G Γ f R)
    {U : Momentum → H →L[ℂ] H} {w : ℂ}
    {L : Type*} [AddCommGroup L] [Module ℂ L]
    {J : EnergyPieces L H} {T : VacuumTranslations H} {F : PointForm J}

theorem BallFamily.centered (u : BallPartition) (hu : e ≤ 1)
    (h : a.realizes r he U w) (b : BallBand G r he U) (c : CenteredBand T F U) :
    Tendsto (fun j => shellRead centerTest.test (shrinkingTransfer e j) U) atTop (𝓝 0) ∧
    ‖U 0‖ ≤ 2 * u.cost R f * e := by
  have g := c.sum b.transfer he (by norm_num : (0:ℝ) < 1/2)
    (C := u.cost R f * e) (fun _ ht _ => by
      rw [← Real.sqrt_eq_rpow]
      exact a.annular u hu h b ht)
  have d : (1/4:ℝ)^((1:ℝ)/2) = 1/2 := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)
  rw [d] at g
  exact ⟨g.1,g.2.trans_eq (by ring)⟩

def centeredRead (V : H →L[ℂ] H) (Ω : H) (X : H →L[ℂ] H) : H →L[ℂ] H :=
  V * (X - ⟪Ω,X Ω⟫_ℂ • (1 : H →L[ℂ] H)) * V

variable {u v : BandFlow H 1} {X : H →L[ℂ] H} {Ω : H}

def BallFamily.time_law (P : ℝ → H →L[ℂ] H) (e : ℝ) (Ω : H)
    (X : H →L[ℂ] H) (u v : BandFlow H 1) : Prop :=
  ∀ t y, bandConjugation u v t (centeredRead (P e) Ω X) y =
    P e ((a.orbit 0).U t (P e y)) - ⟪Ω,X Ω⟫_ℂ • P e y

theorem BallFamily.average_eq (h : a.realizes r he U ⟪Ω,X Ω⟫_ℂ)
    (t : a.time_law P e Ω X u v) :
    timeAverage f (bandConjugation u v) (centeredRead (P e) Ω X) = U 0 := by
  apply ContinuousLinearMap.ext
  intro y
  have k := h 0 y
  have z : ballSpace 0 = 0 := by ext i; fin_cases i <;> rfl
  rw [z,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply] at k
  let D₀ := centeredRead (P e) Ω X
  have hi := timeAverage_integrable f ((bandConjugation_cont u v).clm_apply
    (continuous_const (y := D₀)))
  rw [timeAverage_apply f (bandConjugation_cont u v),ContinuousLinearMap.integral_apply hi]
  simp only [D₀,ContinuousLinearMap.smul_apply,t _ _,smul_sub]
  simp_rw [← (P e).map_smul_of_tower (f.normed volume _)]
  have hj := timeAverage_integrable f ((a.orbit 0).continuous (P e y))
  rw [integral_sub ((P e).integrable_comp hj) (timeAverage_integrable f continuous_const),
      f.integral_normed_smul,(P e).integral_comp_comm hj,eq_sub_iff_add_eq.mpr k]
  simp only [read,ObservationOrbit.smear_val,ObservationOrbit.average]
  simp_rw [← Complex.coe_smul]
  rfl

#print axioms XuGap.BallFamily.centered
#print axioms XuGap.BallFamily.average_eq

end XuGap
