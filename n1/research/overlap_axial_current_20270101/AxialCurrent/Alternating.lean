import AxialCurrent.Top

/-! The zero highest component forces alternation by two Weyl rotations and a shear. -/

noncomputable section

open Filter Topology Set Function
open Complex Matrix GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.FieldNodes LatticeDag.Symmetry LatticeDag.Split
open LatticeDag.NameList LatticeDag.RingSplit Recon.Quarter
open LatticeDag.RingSplit.FreeModel (freeM)
open scoped SchwartzMap ComplexConjugate InnerProductSpace
open MeasureTheory LatticeDag.Action LatticeDag.Charges LatticeDag.WardLabels
open LatticeDag.Flow
open LatticeDag.Xi LatticeDag.Decay
open TraceSpin
namespace AxialCurrent

variable {T : Theory}

def rem (T : Theory) (k : Fin 2) := answer T 1 k 0

theorem all_rows (s : AnswerSpin T) (z : answer T 1 1 1 = 0) (A : SL2) (k : Fin 2) :
    part T k ((A⁻¹).1 1 0) ((A⁻¹).1 1 1) = 0 := by
  have w : ((Sl2.wl)⁻¹).1 = !![0,1;-1,0] := by
    rw [Matrix.SpecialLinearGroup.coe_inv]; simp [Sl2.wl,Matrix.adjugate_fin_two]
  have e (B) := (row s A B).symm.trans ((congrArg (T.rot (A,B)) z).trans (map_zero _))
  fin_cases k
  · simpa [w] using e Sl2.wl
  · simpa using e 1

theorem alternate (s : AnswerSpin T) (z : answer T 1 1 1 = 0) (j k i) :
    answer T j k i = eps i j • rem T k := by
  have w : ((Sl2.wl)⁻¹).1 = !![0,1;-1,0] := by
    rw [Matrix.SpecialLinearGroup.coe_inv]; simp [Sl2.wl,Matrix.adjugate_fin_two]
  have x : answer T 0 k 0 = 0 := by simpa [part,w] using all_rows s z Sl2.wl k
  have y : answer T 1 k 1 = 0 := by simpa [part] using all_rows s z 1 k
  let g : SL2 := ⟨!![1,0;1,1], by simp [Matrix.det_fin_two]⟩
  have t : answer T 1 k 0 + answer T 0 k 1 = 0 := by
    simpa [g,part,x,y] using all_rows s z g⁻¹ k
  fin_cases j <;> fin_cases i <;> simp [eps,rem,x,y,eq_neg_of_add_eq_zero_right t]

theorem rem_spin (s : AnswerSpin T) (z : answer T 1 1 1 = 0) : Dotted T (rem T) := by
  intro A B k
  change T.rot (A,B) (answer T 1 k 0) = _
  rw [s]
  calc
    _ = pairAct A (fun a b => eps a b • (∑ c, (B⁻¹).1 k c • rem T c)) 0 1 := by
      simp only [pairAct,alternate s z,Finset.smul_sum,smul_smul]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by module
    _ = _ := by rw [pair_insert]; simp [eps]

end AxialCurrent

#print axioms AxialCurrent.all_rows
#print axioms AxialCurrent.alternate
#print axioms AxialCurrent.rem_spin
