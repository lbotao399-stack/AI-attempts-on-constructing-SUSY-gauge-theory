import ActualOldSharpRawCurrentWordSpinMove432

/-! Literal physical original odd 24 F_{ij}λ_α point rows,
before gamma contraction or fitted short-band reading.
The genuine increasing plane representation uses exact
orientation on the original four clover leaves. Source-only. -/
namespace XuGap
noncomputable section
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 SeaTranslations
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]

theorem actualOldCloverLeafSwap432(i j:Fin 4)(l:Fin 4):
    cloverLeaves j i l=
      (cloverLeaves i j (Equiv.swap (1:Fin 4) 3 l)).reverse.map actualOldCloverInverseLetter432:=by
  fin_cases l <;> rfl

theorem actualOldCloverAxisSwap432(U:Config n)(x:Site n)(i j:Fin 4):
    clover U x j i= -clover U x i j:=by
  unfold clover
  simp_rw [actualOldCloverLeafSwap432 i j,actualOldCloverReverseLeafRead432,star_star]
  have he(l:Fin 4):star (holonomy U x (cloverLeaves i j (Equiv.swap (1:Fin 4) 3 l)))-
    holonomy U x (cloverLeaves i j (Equiv.swap (1:Fin 4) 3 l))=
    -(holonomy U x (cloverLeaves i j (Equiv.swap (1:Fin 4) 3 l))-
      star (holonomy U x (cloverLeaves i j (Equiv.swap (1:Fin 4) 3 l)))):=by abel
  simp_rw [he,Finset.sum_neg_distrib,smul_neg]
  rw [Equiv.sum_comp (Equiv.swap (1:Fin 4) 3)]

theorem actualOldCurvatureCoordAxisSwap432(U:Config n)(x:Site n)(i j:Fin 4)(a:Fin 3):
    curvatureCoord U x j i a= -curvatureCoord U x i j a:=by
  rw [curvatureCoord,actualOldCloverAxisSwap432,curvatureCoord]
  simp [Matrix.mul_neg,traceReal]

abbrev ActualOldIncreasingPlane432:Type:={q:Fin 4×Fin 4//q.1<q.2}

def actualOldOddPlaneRead432(U:Config n)(x:Site n)(i j α:Fin 4):Slot n→ℂ:=
  fun k=>if k.1=x∧k.2.1=α then (curvatureCoord U x i j k.2.2:ℂ) else 0

def actualOldOddIncreasingPlaneRead432(U:Config n)(x:Site n)
    (p:ActualOldIncreasingPlane432)(α:Fin 4):Slot n→ℂ:=
  actualOldOddPlaneRead432 U x p.1.1 p.1.2 α

theorem actualOldOddPlaneOnsite432(U:Config n)(x:Site n)(i j α:Fin 4):
    actualOldOddPlaneRead432 U x i j α=actualOldOnsiteSpinRow432 x α
      (fun a=>(curvatureCoord U x i j a:ℂ) • (1:Matrix (Fin 4) (Fin 4) ℂ)):=by
  funext k
  by_cases hx:k.1=x <;> by_cases ha:k.2.1=α <;>
    simp [actualOldOddPlaneRead432,actualOldOnsiteSpinRow432,hx,ha,Matrix.one_apply,eq_comm]

theorem actualOldOddPlaneReadSwap432(U:Config n)(x:Site n)(i j α:Fin 4)(k:Slot n):
    actualOldOddPlaneRead432 U x j i α k= -actualOldOddPlaneRead432 U x i j α k:=by
  simp [actualOldOddPlaneRead432,actualOldCurvatureCoordAxisSwap432]

/-- Exact same physical translation and one native AP seam,
now individual plane-strength spin source, not gamma contraction. -/
theorem actualOldOddPlaneReadTranslation432(U:Config n)(ν:Fin 4)(x:Site n)(i j α:Fin 4)(k:Slot n):
    spinSeam k.1 ν*actualOldOddPlaneRead432 U (advance x ν) i j α (advance k.1 ν,k.2)=
      spinSeam x ν*actualOldOddPlaneRead432 (step ν U) x i j α k:=by
  rcases k with ⟨y,l,a⟩
  by_cases hy:y=x
  · subst y
    simp [actualOldOddPlaneRead432,actualOldCurvatureCoordTranslate432]
  · have hne:advance y ν≠advance x ν:=(advancePerm ν).injective.ne hy
    simp [actualOldOddPlaneRead432,hy,hne]

end
end XuGap
