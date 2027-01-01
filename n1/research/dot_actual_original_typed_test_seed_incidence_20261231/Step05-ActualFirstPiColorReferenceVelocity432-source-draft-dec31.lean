import Step05ActualFirstPiColorProtectedConnector432
import Step05ActualFirstWindowLocalPairColorSign432
import ActualFirstProtectedReferenceDQ432

/-! Actual reference velocity transforms under the physical color
sign once the literal Y differentiation supplies its H and g
conjugacy. This is the true native H inverse solver, no refit. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped BigOperators Matrix
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

theorem actualFirstSignConjMulVec432 {G:Type}[Fintype G]
    (s:G→ℝ)(hs:∀i,s i*s i=1)(H:Matrix G G ℝ)(v:G→ℝ):
    actualFirstSignConj432 s H *ᵥ (fun j=>s j*v j)=
      fun i=>s i*(H*ᵥv) i:=by
  funext i
  simp only [Matrix.mulVec,dotProduct,actualFirstSignConj432,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  calc
    _=(s j*s j)*(s i*(H i j*v j)):=by ring
    _=_:=by rw [hs,one_mul]

theorem actualFirstPiColorReferenceVelocity432
    (N:ℕ+)(a:Fin 3)(U:Config N.val)
    (W:ActualFramePairRoutes N.val I FrameOrder)
    (z:FrameVec I)(b:ActualFrameInput N.val)
    (hH:IsUnit (actualFrameJacobian U W 0 z).det)
    (hJac:actualFrameJacobian (actualFirstPiColorField432 a U) W 0
      (actualFirstPiColorFrameVec432 a z)=
      actualFirstSignConj432 (fun p:FrameSlot I=>actualFirstPiColorSign432 a p.2)
        (actualFrameJacobian U W 0 z))
    (hg:(fderiv ℝ (fun t:ℝ=>actualFrameY (actualFirstPiColorField432 a U) W
      (t • actualFirstPiColorInput432 a b) (actualFirstPiColorFrameVec432 a z)) 0 1)=
      actualFirstPiColorFrameVec432 a
        (fderiv ℝ (fun t:ℝ=>actualFrameY U W (t • b) z) 0 1)):
    actualFirstReferenceFrameVelocity432 N (actualFirstPiColorField432 a U) W
      (actualFirstPiColorFrameVec432 a z) (actualFirstPiColorInput432 a b)=
      actualFirstPiColorFrameVec432 a (actualFirstReferenceFrameVelocity432 N U W z b):=by
  let s:=fun p:FrameSlot I=>actualFirstPiColorSign432 a p.2
  have hs:∀p,s p*s p=1:=by
    intro p
    unfold s actualFirstPiColorSign432
    split <;> norm_num
  unfold actualFirstReferenceFrameVelocity432
  dsimp
  rw [hJac,hg,actualFirstSignConjInverse432 s hs _ hH]
  rw [show actualFirstPiColorFrameVec432 a
    (fderiv ℝ (fun t:ℝ=>actualFrameY U W (t • b) z) 0 1)=
    (fun p=>s p*(fderiv ℝ (fun t:ℝ=>actualFrameY U W (t • b) z) 0 1) p) from rfl]
  rw [actualFirstSignConjMulVec432 s hs]
  funext p
  simp [s,actualFirstPiColorFrameVec432]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstPiColorReferenceVelocity432
