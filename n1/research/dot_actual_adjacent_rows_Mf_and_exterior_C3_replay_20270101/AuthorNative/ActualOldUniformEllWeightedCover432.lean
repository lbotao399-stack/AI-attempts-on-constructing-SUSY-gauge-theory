import ActualOldUniformEllCoverRetry432

/-! Fixed actual positive before-L rate for literal old ell
coefficients, including polynomial-free exponential weight.
All sum is the true Z^4 lift length. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators

def actualOldUniformEllWeightedMass432 (J:ℕ)(κmin:ℝ)(row:ActualOrdinaryRowConstants):ℝ:=
  actualOldHistUniformEllCap432 J κmin row*
    ∑' z:LiftVector,Real.exp (-(actualOldHistUniformContourWidth432 J κmin row/4)*
      (actualOrdinaryEllCoverLength432 z:ℝ))

theorem actualOldUniformEllWeightedCover432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (a b:HistTwo):
    let η:=actualOldHistUniformContourWidth432 J κmin row/4
    0<η∧
      Summable (fun z:LiftVector=>Real.exp (η*(actualOrdinaryEllCoverLength432 z:ℝ))*
        |actualOldLiteralEllCoeff432 steps row z a b|)∧
      (∑'z:LiftVector,Real.exp (η*(actualOrdinaryEllCoverLength432 z:ℝ))*
        |actualOldLiteralEllCoeff432 steps row z a b|)≤actualOldUniformEllWeightedMass432 J κmin row:=by
  dsimp only
  let η:=actualOldHistUniformContourWidth432 J κmin row/4
  let C:=actualOldHistUniformEllCap432 J κmin row
  obtain ⟨hw,hC,hBound,hAbs⟩:=actualOldUniformEllCover432 J steps hA hJ κmin hmin hκ row hRow
  have hη:0<η:=by dsimp [η]; positivity
  have hGeom:Summable (fun z:LiftVector=>Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ))):=by
    have he:(fun z:LiftVector=>Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)))=
        (fun z:LiftVector=>Real.exp (-η)^actualOrdinaryEllCoverLength432 z):=by
      funext z
      rw [←Real.exp_nat_mul]
      congr 1
      ring
    rw [he]
    exact actualOrdinaryEllCoverGeomSummable432 _ (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  have hG:=hGeom.mul_left C
  have hCap:∀z:LiftVector,
      Real.exp (η*(actualOrdinaryEllCoverLength432 z:ℝ))*|actualOldLiteralEllCoeff432 steps row z a b|≤
        C*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)):=by
    intro z
    apply (mul_le_mul_of_nonneg_left (hBound z a b) (Real.exp_pos _).le).trans_eq
    rw [←mul_assoc,mul_comm (Real.exp _),mul_assoc,←Real.exp_add]
    congr 2
    dsimp [η]
    ring
  have hS:Summable (fun z:LiftVector=>Real.exp (η*(actualOrdinaryEllCoverLength432 z:ℝ))*
      |actualOldLiteralEllCoeff432 steps row z a b|):=
    Summable.of_nonneg_of_le (fun _=>mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) hCap hG
  refine ⟨hη,hS,?_⟩
  have hSum:=hS.tsum_le_tsum hCap hG
  rw [tsum_mul_left] at hSum
  exact hSum

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldUniformEllWeightedCover432
