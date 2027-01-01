import ActualHistoryExteriorMatrixContract432

/-! Literal actual d3 d2=0. Use exact matrix contraction reindex at
negative momentum and the actual same-index contraction square.
No brute matrix expansion or alternating-symbol assumption.
Source-only. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

/-- Matrix row contraction of a supported degree-four coordinate
column, used twice. -/
theorem actualHistD2sharpD3sharpZero432 (p:HistMomentum):
    histDnextStar 2 p*histDnextStar 3 p=0:=by
  classical
  ext I K
  let u:HistExteriorSymbol:=fun _ J=>if J=K.val then 1 else 0
  have hRead (J:HistFace 3):
      histDnextStar 3 p J K=histExteriorContract (-1) 4 u p J.val:=by
    calc
      _=∑L:HistFace 4,histDnextStar 3 p J L*(if L=K then 1 else 0):=by simp
      _=_:=actualHistExteriorMatrixContractSharp432 3 p J
        (fun L=>if L=K then 1 else 0) (fun L=>u p L) (fun L=>by
          simp [u,Subtype.ext_iff])
  rw [Matrix.mul_apply]
  simp_rw [hRead]
  rw [actualHistExteriorMatrixContractSharp432 2 p I
      (fun J=>histExteriorContract (-1) 4 u p J.val)
      (fun J=>histExteriorContract (-1) 4 u p J) (fun J=>rfl)]
  exact actualHistExteriorContractSquareZero432 (-1) 4 (by decide) u p I.val

theorem actualHistD3D2Zero432 (p:HistMomentum):histDnext 3 p*histDnext 2 p=0:=by
  have h:=congrArg Matrix.transpose (actualHistD2sharpD3sharpZero432 (-p))
  simpa [histDnextStar,Matrix.transpose_mul] using h

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistD3D2Zero432
