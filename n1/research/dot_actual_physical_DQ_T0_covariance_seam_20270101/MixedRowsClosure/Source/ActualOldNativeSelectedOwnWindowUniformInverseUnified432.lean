import OriginalActualResolventExponential851
import ActualOldNativePhysicalWindowResidualUnified432

/-! Existing native uniform exponential selected resolvent bound
applied to EACH genuine principal window of the SAME actual full
selected Gram. Not a uniform arbitrary independent local inverse. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix XuGap.ActualResolventExponential851 XuGap.ActualPrincipalWeightedDefect851
  XuGap.ActualPrincipalGramSpectral851 XuGap.ActualPrincipalPathPower851
  XuGap.ActualPhysicalWindowResidual851
open scoped BigOperators Matrix.Norms.L2Operator
variable {G:Type}[Fintype G][DecidableEq G]

theorem actualSelectedLocalGramShift432 (A:Matrix G G ℝ)(O:NativeWindowRoster G)
    (u:ℝ)(i:G):
    actualLocalGram A O u i=actualWindow A (O.embed i)+u•(1:Matrix (O.patch i) (O.patch i) ℝ):=by
  ext x y
  simp [actualLocalGram,actualWindow,NativeWindowRoster.embed,Matrix.one_apply]

theorem actualSelectedOwnWindowUniformInverse432
    (A:Matrix G G ℝ)(O:NativeWindowRoster G)(m M u:ℝ)
    (hm:0<m)(hM:m<M)(hu:0≤u)
    (hL:(A-m•(1:Matrix G G ℝ)).PosSemidef)
    (hU:(M•(1:Matrix G G ℝ)-A).PosSemidef)
    (d:G→G→ℝ)(ρ B:ℝ)(hρ:0<ρ)(hB:0≤B)
    (hzero:∀i,d i i=0)(hd:∀i j,0≤d i j)(htri:∀i j k,d i j≤d i k+d k j)
    (hrow:∀i,∑j:G,weightAbs d ρ A i j≤B)(j i:G):
    let q:=(M-m)/M
    let W:=1+B/M
    |actualRtilde A O u j i|≤
      (M+u)⁻¹*splitConstant ρ W q*Real.exp (-splitRate ρ W q*d j i):=by
  letI:Nonempty (O.patch i):=⟨O.index i⟩
  let q:=(M-m)/M
  let W:=1+B/M
  have hMp:=hm.trans hM
  by_cases hj:j∈O.patch i
  · have hp:=actualPrincipalBounds A (O.embed i) m M hL hU
    have hlocal:=actualResolventUniformExp (actualWindow A (O.embed i)) m M u
      hm hM hu hp.1 hp.2 (fun x y=>d (O.embed i x) (O.embed i y)) ρ B
      hρ hB (fun x=>hzero _) (fun x y=>hd _ _) (fun x y z=>htri _ _ _)
      (actualWindowWeightedRow A (O.embed i) d ρ B hrow) ⟨j,hj⟩ (O.index i)
    unfold actualRtilde
    rw [dif_pos hj,actualSelectedLocalGramShift432]
    exact hlocal
  · rw [actualExteriorColumn A O u i j hj,abs_zero]
    have hW:1≤W:=by dsimp [W]; linarith [div_nonneg hB hMp.le]
    have hq:0<q:=div_pos (by linarith) hMp
    have hql:q<1:=(div_lt_iff₀ hMp).mpr (by linarith)
    have hWlog:0≤Real.log W:=Real.log_nonneg hW
    have hWp:0<W:=lt_of_lt_of_le zero_lt_one hW
    have hqinv:0<1-q:=sub_pos.mpr hql
    unfold splitConstant splitAlpha
    positivity

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualSelectedOwnWindowUniformInverse432
