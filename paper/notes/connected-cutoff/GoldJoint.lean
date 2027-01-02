import GoldColumnLimit

/-! Joint realization with pointwise column quotients at every retained
orbit. The diagonal budget enters only in the compactness assertion
for the column. Neither the vacuum nor the exact identities require it. -/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
namespace Paper.Occupied
open YM YM.CF YM.CF.Vale YM.Lattice YM.Wilson MeasureTheory Filter ConnectedCutoff
open YM.CF.Cube YM.CF.Skye YM.CF.Scree
open scoped Matrix.Norms.L2Operator ComplexOrder Topology
noncomputable section

variable {a : Side}

/-- Normalization by the retained partition of this same law. -/
def beamProbability (z : Orbit a → ℂ) (s : Orbit a) : ℂ := z s / ∫ u, z u ∂city _

structure JointReading (D : ℝ) (z y : Orbit a → ℂ) (e : ℂ)
    (H F : C(GaugeField (a*2),ℂ)) : Prop where
  vacuum : H ∈ retainedVacua a D
  normalized : ∀ s, H (readLinks s) = beamProbability z s
  total : (∫ s, H (readLinks s) ∂city _) = 1
  test : ∀ s, F (readLinks s) = y s / z s
  value : (∫ s, H (readLinks s) * F (readLinks s) ∂city _) = e

namespace JointReading

theorem joint_unique {D : ℝ} {z y : Orbit a → ℂ} {e : ℂ}
    {H F H' F' : C(GaugeField (a*2),ℂ)}
    (h : JointReading D z y e H F) (h' : JointReading D z y e H' F') :
    H = H' ∧ F = F' := by
  let s := fun U : GaugeField (a*2) => (show Orbit a from (portLinks U,Classical.arbitrary _))
  exact ⟨ContinuousMap.ext fun U => (h.normalized (s U)).trans (h'.normalized (s U)).symm,
         ContinuousMap.ext fun U => (h.test (s U)).trans (h'.test (s U)).symm⟩

end JointReading

variable {K : Pressure.Teller SU.group} {R : RG.Patch}
    {L : Precision.ChartRatio SU.group} {W : Hom.Postal}
    (G : Gold K R L W) (m B : Side) (β : ℕ → ℝ) (i d : ℕ)
    {D : ℝ} (hD : |β (i+1)*K.bind.penalty| ≤ D)
    {b : ℝ} {w : SU2 → ℝ} (h : ChiralEntry (cell m B R.L (i+(d+1))) b w)
include hD h

theorem retainedBeam_joint
    {O : GaugeField (cell m B R.L (i+(d+1))*2) → Grassmann (cell m B R.L (i+(d+1)))}
    (ho : Tame O) :
    let Z := retainedBeam G m B β i (d+1) b w (fun _ => 1)
    let Y := retainedBeam G m B β i (d+1) b w O
    ∃ H F, JointReading D Z Y (expectation b w O) H F := by
  intro Z Y
  have hi := (sourceBeam_read h (tame_const 1)).1
  have hn := (sourceBeam_quotient h ho).1
  obtain ⟨H,hH,hnorm,ht⟩ := goldPush_vacuum G m B β i d hD 0 hi (sourceBeam_vacuum_nonneg h) hn
  obtain ⟨F,hF,_,he⟩ := retainedBeam_continuous G m B β i d h ho
  have hz (s) : H (readLinks s) = beamProbability Z s := by
    unfold beamProbability Z retainedBeam
    rw [(goldPush_balance G m B β i (d+1) 0 hi).2]
    exact hnorm s
  refine ⟨H,F,hH,hz,ht,hF,?_⟩
  rw [← he,← integral_div]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  change H (readLinks s) * F (readLinks s) = Z s * F (readLinks s) / ∫ u, Z u ∂city _
  rw [hz,beamProbability,div_mul_eq_mul_div]

theorem retainedBeam_column_joint {j : ℕ} (x : Fin j → Lattice (cell m B R.L (i+(d+1))))
    (l : Fin j → Field) (Z : Matrix Field Field ℂ) :
    let v := retainedBeam G m B β i (d+1) b w (fun _ => 1)
    let y := retainedBeam G m B β i (d+1) b w (column x l Z)
    ∃ H F, JointReading D v y (expectation b w (column x l Z)) H F ∧
      ∀ (r M : ℝ), Function.Injective x → 0 < r → 0 ≤ M →
        ((∏ t, ∑ p, ‖Z (l t) p‖ * pairedFactor r p) * Real.sqrt j.factorial) *
          diagonalSum x r (expectation b w) ≤ M →
        F ∈ retainedTests (cell m B R.L i) D M := by
  intro v y
  have ho := column_tame x l Z
  obtain ⟨H,F,hf⟩ := retainedBeam_joint G m B β i d hD h ho
  refine ⟨H,F,hf,fun r M hx hr hM hm => ?_⟩
  have hb := sourceBeam_diagonal_norm h x r ho (by
    intro V hV
    rw [mul_assoc]
    exact local_column_bound _ _ hV V hr _ hx _ _ (diagonalSum_nonneg x r _)
      (diagonalSum_bound x r _ _ V)) hm
  exact goldPush_ratio_mem G m B β i d hD hM 0 (sourceBeam_read h ho).1
    (sourceBeam_read h (tame_const 1)).1 (sourceBeam_vacuum_nonneg h)
    (sourceBeam_quotient h ho).1 hb F hf.test

end
end Paper.Occupied
