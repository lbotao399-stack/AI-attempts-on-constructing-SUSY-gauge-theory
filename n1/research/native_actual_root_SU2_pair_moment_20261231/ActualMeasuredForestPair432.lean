import ActualMeasuredForestU01HaarOrbit432
import ActualMeasuredForestCycle432
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
noncomputable section
namespace ActualMeasuredForestPair432
open scoped Matrix BigOperators
open Complex Matrix MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open ActualMeasuredForestU01432 ActualMeasuredForestCycle432

def rowPair (p : List (SU2 × SU2)) (a c b d : Fin 3) (g : SU2) : ℂ :=
  adMatrix (terminal g p) a b * adMatrix (terminal g p) c d

def pairInt (p : List (SU2 × SU2)) (a c b d : Fin 3) : ℂ :=
  ∫ g : SU2, rowPair p a c b d g ∂gaugeHaar

theorem axisLeftSame (a b : Fin 3) (g : SU2) :
    adMatrix (axisTurn a*g) a b = adMatrix g a b := by
  rw [adjoint_mul,Matrix.mul_apply]
  simp_rw [axisAdjoint]
  rw [Finset.sum_eq_single a]
  · simp
  · intro j hj hja
    simp [Ne.symm hja]
  · simp

theorem pairOff (p : List (SU2 × SU2)) (a c b d : Fin 3) (h : a ≠ c) :
    pairInt p a c b d = 0 := by
  unfold pairInt
  let k := heldProduct p * axisTurn a * (heldProduct p)⁻¹
  apply integral_eq_zero_of_mul_left_eq_neg (g := k)
  intro g
  unfold rowPair
  change adMatrix (terminal ((heldProduct p*axisTurn a*(heldProduct p)⁻¹)*g) p) a b *
    adMatrix (terminal ((heldProduct p*axisTurn a*(heldProduct p)⁻¹)*g) p) c d = _
  rw [realize_terminal_left,axisLeftSame,axisLeftNeg _ _ _ _ h,mul_neg]

theorem cycleLeft0 (g : SU2) (b : Fin 3) :
    adMatrix (cycleTurn*g) 0 b = adMatrix g 1 b := by
  rw [adjoint_mul, Matrix.mul_apply, Fin.sum_univ_three]
  simp only [cycleAdjoint]
  have h0 : cycleColor 0 = 2 := rfl
  have h1 : cycleColor 1 = 0 := rfl
  have h2 : cycleColor 2 = 1 := rfl
  rw [h0,h1,h2]
  norm_num <;> simp [show (0 : Fin 3) ≠ 2 from by decide, show (1 : Fin 3) ≠ 2 from by decide]

theorem cycleLeft1 (g : SU2) (b : Fin 3) :
    adMatrix (cycleTurn*g) 1 b = adMatrix g 2 b := by
  rw [adjoint_mul, Matrix.mul_apply, Fin.sum_univ_three]
  simp only [cycleAdjoint]
  have h0 : cycleColor 0 = 2 := rfl
  have h1 : cycleColor 1 = 0 := rfl
  have h2 : cycleColor 2 = 1 := rfl
  rw [h0,h1,h2]
  norm_num <;> simp [show (0 : Fin 3) ≠ 2 from by decide, show (1 : Fin 3) ≠ 2 from by decide]

theorem diag01 (p : List (SU2 × SU2)) (b d : Fin 3) :
    pairInt p 0 0 b d = pairInt p 1 1 b d := by
  let k := heldProduct p * cycleTurn * (heldProduct p)⁻¹
  have h := integral_mul_left_eq_self (μ := gaugeHaar) (rowPair p 0 0 b d) k
  have he : (fun g => rowPair p 0 0 b d (k*g)) = rowPair p 1 1 b d := by
    funext g
    unfold rowPair
    change adMatrix (terminal ((heldProduct p*cycleTurn*(heldProduct p)⁻¹)*g) p) 0 b *
      adMatrix (terminal ((heldProduct p*cycleTurn*(heldProduct p)⁻¹)*g) p) 0 d = _
    rw [realize_terminal_left,cycleLeft0,cycleLeft0]
  rw [he] at h
  exact h.symm

theorem diag12 (p : List (SU2 × SU2)) (b d : Fin 3) :
    pairInt p 1 1 b d = pairInt p 2 2 b d := by
  let k := heldProduct p * cycleTurn * (heldProduct p)⁻¹
  have h := integral_mul_left_eq_self (μ := gaugeHaar) (rowPair p 1 1 b d) k
  have he : (fun g => rowPair p 1 1 b d (k*g)) = rowPair p 2 2 b d := by
    funext g
    unfold rowPair
    change adMatrix (terminal ((heldProduct p*cycleTurn*(heldProduct p)⁻¹)*g) p) 1 b *
      adMatrix (terminal ((heldProduct p*cycleTurn*(heldProduct p)⁻¹)*g) p) 1 d = _
    rw [realize_terminal_left,cycleLeft1,cycleLeft1]
  rw [he] at h
  exact h.symm

theorem rowTrace (g : SU2) (b d : Fin 3) :
    (∑ a : Fin 3, adMatrix g a b * adMatrix g a d) =
      if b=d then 1 else 0 := by
  have h := congrArg (fun M : Mat3 => M b d) (adjoint_unitaryL g)
  simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, adMatrix] using h

theorem fundContinuous : Continuous fundamental := by
  unfold fundamental XuGap.ActualSU2HaarU01.mat
  exact continuous_subtype_val.comp continuous_subtype_val

theorem adjEntryContinuous (a b : Fin 3) :
    Continuous (fun g : SU2 => adMatrix g a b) := by
  unfold adMatrix adjColor traceReal Matrix.trace
  have hf := fundContinuous
  fun_prop

theorem rowPairIntegrable (p : List (SU2 × SU2)) (a c b d : Fin 3) :
    Integrable (rowPair p a c b d) gaugeHaar := by
  have ht : Continuous (fun g : SU2 => terminal g p) := by
    unfold terminal
    fun_prop
  have hc : Continuous (rowPair p a c b d) :=
    ((adjEntryContinuous a b).comp ht).mul ((adjEntryContinuous c d).comp ht)
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem pairDiag0 (p : List (SU2 × SU2)) (b d : Fin 3) :
    pairInt p 0 0 b d = (if b=d then 1 else 0)/3 := by
  have hs : (∑ a : Fin 3, pairInt p a a b d) = (if b=d then 1 else 0) := by
    unfold pairInt
    rw [← integral_finsetSum Finset.univ (fun a _ => rowPairIntegrable p a a b d)]
    have he : (fun g : SU2 => ∑ a : Fin 3, rowPair p a a b d g) =
        fun _ => if b=d then (1:ℂ) else 0 := by
      funext g
      exact rowTrace (terminal g p) b d
    rw [he,integral_const]
    simp [XuGap.ActualSU2HaarU01.haar_univ]
  rw [Fin.sum_univ_three,← diag12 p b d,← diag01 p b d] at hs
  apply (eq_div_iff (by norm_num : (3:ℂ) ≠ 0)).2
  calc pairInt p 0 0 b d * 3 = pairInt p 0 0 b d + pairInt p 0 0 b d + pairInt p 0 0 b d := by ring
    _ = _ := hs

theorem actualRootPair (p : List (SU2 × SU2)) (a c b d : Fin 3) :
    pairInt p a c b d = if a=c then (if b=d then 1 else 0)/3 else 0 := by
  by_cases h : a=c
  · subst c
    rw [if_pos rfl]
    fin_cases a
    · exact pairDiag0 p b d
    · exact (diag01 p b d).symm.trans (pairDiag0 p b d)
    · exact (diag12 p b d).symm.trans ((diag01 p b d).symm.trans (pairDiag0 p b d))
  · rw [if_neg h]
    exact pairOff p a c b d h

#print axioms actualRootPair
end ActualMeasuredForestPair432

