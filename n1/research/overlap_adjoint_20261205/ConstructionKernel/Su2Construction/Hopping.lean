import Su2Construction.Propagation

/-! Propagation and link dependence of the actual signed Wilson hops and
the original finite sign polynomials. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure

open ActualU1PolarityConvergenceU01 ActualU1PolaritySpectralU01

variable {n : ℕ} [NeZero n]

theorem forward (x : Site n) (μ : Fin 4) : reachable 1 x (advance x μ) :=
  ⟨[(μ,true)],le_rfl,rfl⟩

theorem backward (x : Site n) (μ : Fin 4) : reachable 1 (advance x μ) x :=
  ⟨[(μ,false)],le_rfl,retreat_advance x μ⟩

theorem shift_rows (μ : Fin 4) : LocalRows 1 (fun U : Config n => shift U μ) where
  range _ i j h := by
    have he : j.1 ≠ advance i.1 μ := fun e => h (e.symm ▸ forward i.1 μ)
    simp [shift,he]
  equal U V i j h := by simp only [shift,h i.1 (here i.1 1) μ]

theorem reverse_rows (μ : Fin 4) : LocalRows 1 (fun U : Config n => star (shift U μ)) where
  range _ i j h := by
    have he : i.1 ≠ advance j.1 μ := fun e => h (e.symm ▸ backward j.1 μ)
    simp [Matrix.star_apply,shift,he]
  equal U V i j h := by
    by_cases he : i.1 = advance j.1 μ
    · have hj : reachable 1 i.1 j.1 := he.symm ▸ backward j.1 μ
      simp only [Matrix.star_apply,shift,h j.1 hj μ]
    · simp [Matrix.star_apply,shift,he]

theorem wilson_rows : LocalRows 1 (wilsonH (n := n)) := by
  have lap (μ : Fin 4) : LocalRows 1 (fun U : Config n => wilsonLap U μ) :=
    (identity_rows _).sub (((shift_rows μ).add (reverse_rows μ)).scale _)
  have diff (μ : Fin 4) : LocalRows 1 (fun U : Config n => wilsonDiff U μ) :=
    ((shift_rows μ).sub (reverse_rows μ)).scale _
  have hX : LocalRows 1 (wilsonX (n := n)) := by
    have neg : LocalRows 1 (fun _ : Config n => (-1 : Op n)) := by
      simpa only [neg_smul,one_smul] using (identity_rows (n := n) 1).scale (-1:ℂ)
    exact neg.add (sum_rows _ (fun μ U => wilsonLap U μ + liftSpin (gammaSpin μ) * wilsonDiff U μ)
      (fun μ _ => (lap μ).add ((constant_spin _).mul (diff μ))))
  exact (constant_spin _).mul hX

theorem slack_rows : LocalRows 2 (fun U : Config n => slack (wilsonH U)) :=
  (identity_rows _).sub ((wilson_rows.power 2).scale _)

theorem polynomial_rows (L : ℕ) :
    LocalRows (1+2*L) (partialOverlap (n := n) L) := by
  have ht : LocalRows (2*L) (fun U : Config n => ∑ j ∈ Finset.range L,
      (signCoeff j:ℂ) • (slack (wilsonH U))^j) := by
    apply sum_rows
    intro j hj
    exact ((slack_rows.power j).scale _).mono (Nat.mul_le_mul_left 2 (Finset.mem_range.mp hj).le)
  have hh := (wilson_rows.scale (1/16:ℂ)).mul ht
  have hs := (constant_spin gradingSpin).mul hh
  rw [zero_add] at hs
  exact ((identity_rows _).add hs).scale _

theorem kernel_rows (L : ℕ) (m : ℝ) :
    LocalRows (1+2*L) (fun U : Config n => partialKernel L U m) := by
  have ht := (constant_spin chargeSpin).mul
    (((identity_rows (1+2*L)).scale (m:ℂ)).add
      ((polynomial_rows (n := n) L).scale ((1-m:ℝ):ℂ)))
  rw [zero_add] at ht
  exact ht

theorem plaquette_local (U V : Config n) (x : Site n) (μ ν : Fin 4)
    (h : agreeAt 1 x U V) :
    plaquette U x μ ν = plaquette V x μ ν ∧
    ∀ β, plaquetteWeight β (plaquette U x μ ν) = plaquetteWeight β (plaquette V x μ ν) := by
  have he : plaquette U x μ ν = plaquette V x μ ν := by
    simp only [plaquette,h x (here x 1),h _ (forward x μ),h _ (forward x ν)]
  exact ⟨he,fun β => congrArg (plaquetteWeight β) he⟩

end XuGap.Su2Construction
end
