import TargetReconstruction.Turn.PointsTurn
import TargetReconstruction.Cone.TurnCurrent

/-! # The action of a quarter turn on timed target labels -/

namespace TargetReconstruction
open Matrix Complex Paper
noncomputable section

private lemma TurnLabelAxis {i j : Fin 4} (ne : i ≠ j) (ρ μ : Fin 4) :
    (quarterPoint i j (Cone.axis ρ) μ : ℂ) = quarterSign i j ρ μ := by
  by_cases hi : ρ = i
  · subst ρ
    simp [quarterPoint,Cone.axis,PiLp.single_apply,quarterSign,ne,ne.symm]
    split_ifs <;> simp_all
  by_cases hj : ρ = j
  · subst ρ
    simp [quarterPoint,Cone.axis,PiLp.single_apply,quarterSign,ne]
    split_ifs <;> simp_all
  simp [quarterPoint,Cone.axis,PiLp.single_apply,quarterSign,Equiv.swap_apply_of_ne_of_ne hi hj,Ne.symm hi,Ne.symm hj,hj]
  split_ifs <;> simp_all

private def TurnLabelTime (k : Fin 4) : ℂ := if k = 3 then -I else 1

private lemma TurnLabelLor {i j : Fin 4} (ne : i ≠ j) {A B : SL2} (q : QuarterLift i j A B) (ρ μ : Fin 4) :
    TurnLabelTime ρ * lor A B μ ρ = quarterSign i j ρ μ * TurnLabelTime μ := by
  have e := Cone.Turn.wt_rot A B (quarterPoint i j) (quarterPoints i j ne A B q) μ ρ
  rw [TurnLabelAxis ne] at e
  have t (k : Fin 4) : Cone.Turn.wt k * TurnLabelTime k = -I := by
    unfold Cone.Turn.wt TurnLabelTime
    split <;> simp
  apply mul_left_cancel₀ (neg_ne_zero.mpr I_ne_zero)
  calc
    _ = (Cone.Turn.wt μ * lor A B μ ρ) * (TurnLabelTime ρ * TurnLabelTime μ) := by rw [← t μ]; ring
    _ = _ := by rw [← e,← t ρ]; ring

theorem quarterLabelTurn : LabelTurn := by
  intro o h i j ne A B q
  have r (l m : Field) : o.rot (A,B) (unit l) m = coeff A B l m := by
    rw [Flux.Algebra.rot_target h]
    change (Pi.single l 1 ᵥ* coeff A B) m = _
    rw [single_one_vecMul]
    rfl
  ext l m
  change timeFactor l * o.rot (A,B) (unit l) m / timeFactor m = _
  rw [r]
  rcases l with u | ⟨ρ,σ,α⟩ <;> rcases m with v | ⟨μ,ν,β⟩
  · simp [timeFactor,coeff,quarterLabel]
  · simp [coeff,quarterLabel]
  · simp [coeff,quarterLabel]
  · change TurnLabelTime ρ * TurnLabelTime σ * (lor A B μ ρ * lor A B ν σ * spin A B α β) / (TurnLabelTime μ * TurnLabelTime ν) = _
    have nz (k : Fin 4) : TurnLabelTime k ≠ 0 := by unfold TurnLabelTime; split <;> simp
    apply (div_eq_iff (mul_ne_zero (nz μ) (nz ν))).mpr
    have s : spin A B = quarterSpin i j := q
    rw [quarterLabel,s]
    calc
      _ = (TurnLabelTime ρ * lor A B μ ρ) * (TurnLabelTime σ * lor A B ν σ) * quarterSpin i j α β := by ring
      _ = _ := by rw [TurnLabelLor ne q,TurnLabelLor ne q]; ring

end
end TargetReconstruction
