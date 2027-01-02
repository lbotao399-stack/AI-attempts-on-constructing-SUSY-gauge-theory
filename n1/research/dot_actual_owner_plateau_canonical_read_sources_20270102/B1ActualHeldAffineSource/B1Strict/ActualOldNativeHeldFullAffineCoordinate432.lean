import ActualOldNativeSelectedWindowMeanBinding432
import ActualOldNativeActiveZeroExtension432
import ActualOldNativeRatioInactiveSlots432
import ActualOldNativeHeldTreeOneUnified432
/-! Literal original held coordinate on full stored color roster,
with true selected window mean and actual zero extension.
No global stationary replacement of the selected mean. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851
 XuGap.ActualPhysicalWindowResidual851 XuGap.ActualSelectedWindowMean851
 XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
variable {n:ℕ}[NeZero n]{I R:Type}[Fintype I][DecidableEq I][Fintype R]
local notation "G"=>Link n×Fin 3
theorem actualOldNativeHeldFullAffineCoordinate432(w:Windows I G)(A:Rows G R)(O:NativeWindowRoster G)
    (hG:(fullSelectedGram w A).PosDef)(hO:∀i:I,O.patch (w.loc i)=w.patch i)
    (e:I≃w.active)(he:∀i:I,(e i).val=w.loc i)(g:ℝ)(z:I→ℝ):
    actualHeldCoordinate w A g z=
      actualFullMean (fullSelectedGram w A) O (fullSelectedSource w A)+
        g•actualOldNativeActiveZeroExtension432 w.active e z:=by
  classical
  funext x
  by_cases hx:x∈w.active
  · let i:=e.symm ⟨x,hx⟩
    have hloc:w.loc i=x:=by
      rw [←he]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)
    have hh:∃i:I,w.loc i=x:=⟨i,hloc⟩
    unfold actualHeldCoordinate
    rw [dif_pos hh,show Classical.choose hh=i from w.loc.injective ((Classical.choose_spec hh).trans hloc.symm),
      actualOldNativeSelectedWindowMeanBinding432 w A O hO]
    change actualFullMean (fullSelectedGram w A) O (fullSelectedSource w A) (w.loc i)+g*z i=
      actualFullMean (fullSelectedGram w A) O (fullSelectedSource w A) x+g*actualOldNativeActiveZeroExtension432 w.active e z x
    rw [hloc]
    unfold actualOldNativeActiveZeroExtension432
    rw [dif_pos hx]
  · have hn:¬∃i:I,w.loc i=x:=by
      rintro ⟨i,hi⟩
      exact hx (hi ▸ w.live i)
    unfold actualHeldCoordinate
    rw [dif_neg hn]
    simp [actualOldNativeActiveZeroExtension432,hx,
      actualOldNativeFullSelectedMeanInactive432 w A hG O x hx]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeHeldFullAffineCoordinate432
