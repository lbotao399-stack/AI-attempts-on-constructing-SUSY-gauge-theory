import ActualOldNativeFixedThreeListWick432
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
namespace XuGap.ActualGeneratedComponentIntegrated851
open OriginalActualCompletePathMatrix948 OriginalActualThreeListPhysicalPaths851
  OriginalActualThreeListOpenPairPaths851 OriginalActualThreeListArgumentMatrices948
  OriginalActualRectangularThreeListContraction948 MeasureTheory
noncomputable section
set_option maxHeartbeats 2000000
variable {Z:Type}[MeasurableSpace Z]
variable {I J K:Type}
namespace ActualOldNativeHeldPathFamily432
def CoeffMeas (A:ActualOldNativeHeldPathFamily432 Z I J):Prop:=
  ∀i j p,Measurable (fun z=>A.coeff z i j p)
def fixed (A:PathMatrix I J):ActualOldNativeHeldPathFamily432 Z I J:=⟨A,fun _=>A.coef⟩
theorem fixed_meas (A:PathMatrix I J):(fixed (Z:=Z) A).CoeffMeas:=fun _ _ _=>measurable_const
def product [Fintype J](A:ActualOldNativeHeldPathFamily432 Z I J)(B:ActualOldNativeHeldPathFamily432 Z J K):
    ActualOldNativeHeldPathFamily432 Z I K:=
  ⟨mulPath A.shape B.shape,fun z=>(mulPath (A.at z) (B.at z)).coef⟩
theorem product_meas [Fintype J](A:ActualOldNativeHeldPathFamily432 Z I J)(B:ActualOldNativeHeldPathFamily432 Z J K)
    (hA:A.CoeffMeas)(hB:B.CoeffMeas):(A.product B).CoeffMeas:=by
  intro i k p
  exact (hA i p.1 p.2.1).mul (hB p.1 k p.2.2)
def plus (A B:ActualOldNativeHeldPathFamily432 Z I J):ActualOldNativeHeldPathFamily432 Z I J:=
  ⟨addPath A.shape B.shape,fun z=>(addPath (A.at z) (B.at z)).coef⟩
theorem plus_meas (A B:ActualOldNativeHeldPathFamily432 Z I J)
    (hA:A.CoeffMeas)(hB:B.CoeffMeas):(A.plus B).CoeffMeas:=by
  intro i j p
  cases p with
  | inl p=>exact hA i j p
  | inr p=>exact hB i j p
def scaled (w:ℂ)(A:ActualOldNativeHeldPathFamily432 Z I J):ActualOldNativeHeldPathFamily432 Z I J:=
  ⟨scalePath w A.shape,fun z=>(scalePath w (A.at z)).coef⟩
theorem scaled_meas (w:ℂ)(A:ActualOldNativeHeldPathFamily432 Z I J)
    (hA:A.CoeffMeas):(A.scaled w).CoeffMeas:=by
  intro i j p
  exact measurable_const.mul (hA i j p)
def transposed (A:ActualOldNativeHeldPathFamily432 Z I J):ActualOldNativeHeldPathFamily432 Z J I:=
  ⟨transposePath A.shape,fun z=>(transposePath (A.at z)).coef⟩
theorem transposed_meas (A:ActualOldNativeHeldPathFamily432 Z I J)
    (hA:A.CoeffMeas):A.transposed.CoeffMeas:=fun j i p=>hA i j p
def adjoint (A:ActualOldNativeHeldPathFamily432 Z I J):ActualOldNativeHeldPathFamily432 Z J I:=
  ⟨adjPath A.shape,fun z=>(adjPath (A.at z)).coef⟩
theorem adjoint_meas (A:ActualOldNativeHeldPathFamily432 Z I J)
    (hA:A.CoeffMeas):A.adjoint.CoeffMeas:=fun j i p=>(continuous_star : Continuous (star:ℂ→ℂ)).measurable.comp (hA i j p)
def columns (A:ActualOldNativeHeldPathFamily432 Z I J)(B:ActualOldNativeHeldPathFamily432 Z I K):
    ActualOldNativeHeldPathFamily432 Z I (J⊕K):=
  ⟨colPath A.shape B.shape,fun z=>(colPath (A.at z) (B.at z)).coef⟩
theorem columns_meas (A:ActualOldNativeHeldPathFamily432 Z I J)(B:ActualOldNativeHeldPathFamily432 Z I K)
    (hA:A.CoeffMeas)(hB:B.CoeffMeas):(A.columns B).CoeffMeas:=by
  intro i j p
  cases j with
  | inl j=>exact hA i j p
  | inr j=>exact hB i j p
def rows (A:ActualOldNativeHeldPathFamily432 Z I K)(B:ActualOldNativeHeldPathFamily432 Z J K):
    ActualOldNativeHeldPathFamily432 Z (I⊕J) K:=
  ⟨rowPath A.shape B.shape,fun z=>(rowPath (A.at z) (B.at z)).coef⟩
theorem rows_meas (A:ActualOldNativeHeldPathFamily432 Z I K)(B:ActualOldNativeHeldPathFamily432 Z J K)
    (hA:A.CoeffMeas)(hB:B.CoeffMeas):(A.rows B).CoeffMeas:=by
  intro i j p
  cases i with
  | inl i=>exact hA i j p
  | inr i=>exact hB i j p
end ActualOldNativeHeldPathFamily432
open ActualOldNativeHeldPathFamily432
variable {f c:Type}[Fintype f][Fintype c][DecidableEq f]
variable (Pplus J Pc Pminus P M Mc:ActualOldNativeHeldPathFamily432 Z f f)
variable (Ep:ActualOldNativeHeldPathFamily432 Z c f)(Eh:ActualOldNativeHeldPathFamily432 Z f c)
def actualOldNativeFixedCreationFamily432:ActualOldNativeHeldPathFamily432 Z f (ActualSlots f):=
  ⟨actualCreationPath Pplus.shape J.shape Pc.shape,fun z=>(actualCreationPath (Pplus.at z) (J.at z) (Pc.at z)).coef⟩
theorem actualOldNativeFixedCreationMeasurable432
    (hp:Pplus.CoeffMeas)(hj:J.CoeffMeas)(hc:Pc.CoeffMeas):
    (actualOldNativeFixedCreationFamily432 Pplus J Pc).CoeffMeas:=by
  let z0:=fixed (Z:=Z) (zeroPath:PathMatrix f f)
  let u0:=fixed (Z:=Z) (unitPath:PathMatrix f f)
  have hz:z0.CoeffMeas:=fixed_meas _
  have hu:u0.CoeffMeas:=fixed_meas _
  exact columns_meas _ _ (transposed_meas _ (product_meas _ _ hp hj))
    (columns_meas _ _ (columns_meas _ _ hc hz) (columns_meas _ _ hu hz))
def actualOldNativeFixedRemovalFamily432:ActualOldNativeHeldPathFamily432 Z (ActualSlots f) f:=
  ⟨actualRemovalPath Pminus.shape P.shape,fun z=>(actualRemovalPath (Pminus.at z) (P.at z)).coef⟩
theorem actualOldNativeFixedRemovalMeasurable432
    (hm:Pminus.CoeffMeas)(hp:P.CoeffMeas):
    (actualOldNativeFixedRemovalFamily432 Pminus P).CoeffMeas:=by
  let z0:=fixed (Z:=Z) (zeroPath:PathMatrix f f)
  let u0:=fixed (Z:=Z) (unitPath:PathMatrix f f)
  have hz:z0.CoeffMeas:=fixed_meas _
  have hu:u0.CoeffMeas:=fixed_meas _
  exact rows_meas _ _ hm (rows_meas _ _ (rows_meas _ _ hz (adjoint_meas _ hp)) (rows_meas _ _ hz hu))
theorem actualOldNativeFixedOpenPathMeasurable432
    (hplus:Pplus.CoeffMeas)(hJ:J.CoeffMeas)(hPc:Pc.CoeffMeas)(hminus:Pminus.CoeffMeas)
    (hP:P.CoeffMeas)(hEp:Ep.CoeffMeas)(hEh:Eh.CoeffMeas):
    (actualOldNativeFixedOpenPath432 Pplus J Pc Pminus P Ep Eh).CoeffMeas:=by
  let X:=actualOldNativeFixedCreationFamily432 Pplus J Pc
  let Y:=actualOldNativeFixedRemovalFamily432 Pminus P
  have hX:X.CoeffMeas:=actualOldNativeFixedCreationMeasurable432 Pplus J Pc hplus hJ hPc
  have hY:Y.CoeffMeas:=actualOldNativeFixedRemovalMeasurable432 Pminus P hminus hP
  exact columns_meas _ _ (transposed_meas _ (product_meas _ _ hEp hX)) (product_meas _ _ hY hEh)
def actualOldNativeFixedOrderedFamily432:ActualOldNativeHeldPathFamily432 Z (ActualSlots f) (ActualSlots f):=
  ⟨orderedPath (actualRemovalPath Pminus.shape P.shape) M.shape Mc.shape
    (actualCreationPath Pplus.shape J.shape Pc.shape),
    fun z=>(orderedPath (actualRemovalPath (Pminus.at z) (P.at z)) (M.at z) (Mc.at z)
      (actualCreationPath (Pplus.at z) (J.at z) (Pc.at z))).coef⟩
theorem actualOldNativeFixedOrderedMeasurable432
    (hplus:Pplus.CoeffMeas)(hJ:J.CoeffMeas)(hPc:Pc.CoeffMeas)(hminus:Pminus.CoeffMeas)
    (hP:P.CoeffMeas)(hM:M.CoeffMeas)(hMc:Mc.CoeffMeas):
    (actualOldNativeFixedOrderedFamily432 Pplus J Pc Pminus P M Mc).CoeffMeas:=by
  let X:=actualOldNativeFixedCreationFamily432 Pplus J Pc
  let Y:=actualOldNativeFixedRemovalFamily432 Pminus P
  have hX:X.CoeffMeas:=actualOldNativeFixedCreationMeasurable432 Pplus J Pc hplus hJ hPc
  have hY:Y.CoeffMeas:=actualOldNativeFixedRemovalMeasurable432 Pminus P hminus hP
  exact plus_meas _ _ (transposed_meas _ (product_meas _ _ (product_meas _ _ hY hM) hX))
    (product_meas _ _ (product_meas _ _ hY hMc) hX)
end
end XuGap.ActualGeneratedComponentIntegrated851
#print axioms XuGap.ActualGeneratedComponentIntegrated851.ActualOldNativeHeldPathFamily432.product_meas
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualOldNativeFixedOpenPathMeasurable432
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualOldNativeFixedOrderedMeasurable432
namespace XuGap.ActualGeneratedComponentIntegrated851
open OriginalActualCompletePathMatrix948 OriginalActualThreeListPhysicalPaths851
  OriginalActualThreeListOpenPairPaths851 OriginalActualThreeListArgumentMatrices948
  OriginalActualRectangularThreeListContraction948 MeasureTheory
open ActualOldNativeHeldPathFamily432
noncomputable section
set_option maxHeartbeats 1000000
variable {Z:Type}[MeasurableSpace Z]
variable {f:Type}[Fintype f][DecidableEq f]
variable (Pplus J Pc Pminus P M Mc:ActualOldNativeHeldPathFamily432 Z f f)
theorem actualOldNativePathCoefCast432 {A B:PathMatrix (ActualSlots f) (ActualSlots f)}
    (e:A=B)(i j:ActualSlots f)(p:A.Path i j):
    A.coef i j p=B.coef i j (cast (congrArg (fun C=>C.Path i j) e) p):=by
  cases e
  rfl
theorem actualOldNativeFixedBranchCoeffMeas432
    (B:ActualOldNativeHeldPathFamily432 Z (ActualSlots f) (ActualSlots f))(hB:B.CoeffMeas)
    (Q0:PathMatrix (ActualSlots f) (ActualSlots f))(Q:Z→PathMatrix (ActualSlots f) (ActualSlots f))
    (e0:Q0=B.shape)(e:∀z,Q z=B.at z)(i j:ActualSlots f)
    (hp:∀z,Q0.Path i j=(Q z).Path i j)(p:Q0.Path i j):
    Measurable (fun z=>(Q z).coef i j (cast (hp z) p)):=by
  let p0:B.shape.Path i j:=cast (congrArg (fun C=>C.Path i j) e0) p
  have he (z:Z):(Q z).coef i j (cast (hp z) p)=B.coeff z i j p0:=by
    calc
      _=(B.at z).coef i j (cast (congrArg (fun C=>C.Path i j) (e z)) (cast (hp z) p)):=
        actualOldNativePathCoefCast432 (e z) i j _
      _=B.coeff z i j p0:=by rw [cast_cast]; rfl
  rw [funext he]
  exact hB i j p0
theorem actualOldNativeFixedPairPathMeasurable432
    (hplus:Pplus.CoeffMeas)(hJ:J.CoeffMeas)(hPc:Pc.CoeffMeas)(hminus:Pminus.CoeffMeas)
    (hP:P.CoeffMeas)(hM:M.CoeffMeas)(hMc:Mc.CoeffMeas):
    (actualOldNativeFixedPairPath432 Pplus J Pc Pminus P M Mc).CoeffMeas:=by
  let A:=actualOldNativeFixedOrderedFamily432 Pplus J Pc Pminus P M Mc
  have hA:A.CoeffMeas:=actualOldNativeFixedOrderedMeasurable432 Pplus J Pc Pminus P M Mc hplus hJ hPc hminus hP hM hMc
  intro i j p
  let Q0:=chooseSource actualSide A.shape i j
  let Q:=fun z=>chooseSource actualSide (A.at z) i j
  let hq:∀z,Q0.Path i j=(Q z).Path i j:=fun z=>actualOldNativeFixedPairPathShape432 Pplus J Pc Pminus P M Mc z i j
  change Measurable (fun z=>(Q z).coef i j (cast (hq z) p))
  by_cases h:actualSide i=actualSide j
  · let B := (A.scaled (1/2)).plus ((A.transposed).scaled (-1/2))
    have hB:B.CoeffMeas:=plus_meas _ _ (scaled_meas _ _ hA) (scaled_meas _ _ (transposed_meas _ hA))
    have e0:Q0=B.shape:=by unfold Q0 chooseSource; rw [if_pos h]; rfl
    have e (z:Z):Q z=B.at z:=by unfold Q chooseSource; rw [if_pos h]; rfl
    exact actualOldNativeFixedBranchCoeffMeas432 B hB Q0 Q e0 e i j hq p
  · have e0:Q0=A.shape:=by unfold Q0 chooseSource; rw [if_neg h]
    have e (z:Z):Q z=A.at z:=by unfold Q chooseSource; rw [if_neg h]
    exact actualOldNativeFixedBranchCoeffMeas432 A hA Q0 Q e0 e i j hq p
end
end XuGap.ActualGeneratedComponentIntegrated851
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualOldNativeFixedPairPathMeasurable432
