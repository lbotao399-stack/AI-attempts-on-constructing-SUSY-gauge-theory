import ChargeCalibration.BareWord

namespace ChargeCalibration
open LatticeGap LatticeDag XuGap.ActualFiniteSU2OverlapU01

/-- A single choice at a cutoff for both laws. Dimension in polyDim
is twice the canonical dimension. The scalar may depend on the cutoff. -/
structure Stencil where
  T : Fin 4 → Fin 4 → Raw
  dim : ∀ μ ν, T μ ν ∈ polyDim 8
  x : ℝ
  scalar : ℝ

variable {n : ℕ} [NeZero n] (F : Law n) (a β v : ℝ) (t : Stencil)

noncomputable def stressWord : Config n → Obs n :=
  ∑ μ, oneProfile F a (t.T μ μ)

noncomputable def mainWord : Config n → Obs n :=
  (t.x : ℂ) • stressWord F a t + (t.scalar : ℂ) • (1 : Config n → Obs n)

/-- The remaining insertion, at the level of the actual lattice words.
It includes any unremoved scalar from the other boundary condition. -/
noncomputable def residual : Config n → Obs n :=
  (↑(-v) : ℂ) • bareWord F - mainWord F a t

theorem stress_good : stressWord F a t ∈ Compact.Good n :=
  Submodule.sum_mem _ fun _ _ => one_good F a _

theorem main_good : mainWord F a t ∈ Compact.Good n :=
  (Compact.Good n).add_mem ((Compact.Good n).smul_mem _ (stress_good F a t))
    ((Compact.Good n).smul_mem _ (Compact.good_const 1))

theorem residual_good : residual F a v t ∈ Compact.Good n :=
  (Compact.Good n).sub_mem ((Compact.Good n).smul_mem _ (bare_good F)) (main_good F a t)

theorem split_word :
    -v * value F β (bareWord F) = t.x * value F β (stressWord F a t) +
      t.scalar * value F β 1 + value F β (residual F a v t) := by
  have he := value_add F β (main_good F a t) (residual_good F a v t)
  rw [residual, add_sub_cancel, value_smul] at he
  rw [he]
  congr 1
  unfold mainWord
  have h1 : (1 : Config n → Obs n) ∈ Compact.Good n := Compact.good_const 1
  rw [value_add F β ((Compact.Good n).smul_mem (t.x : ℂ) (stress_good F a t))
    ((Compact.Good n).smul_mem (t.scalar : ℂ) h1), value_smul, value_smul]

noncomputable def readField (Q : Raw) : ℝ :=
  value F β (oneProfile F a Q) / plainValue n β

theorem read_diagonal :
    value F β (stressWord F a t) / plainValue n β = ∑ μ, readField F a β (t.T μ μ) := by
  rw [stressWord, value_sum _ _ _ (fun _ => one_good _ _ _), Finset.sum_div]
  rfl

end ChargeCalibration

#print axioms ChargeCalibration.stress_good
#print axioms ChargeCalibration.main_good
#print axioms ChargeCalibration.residual_good
#print axioms ChargeCalibration.split_word
#print axioms ChargeCalibration.read_diagonal
