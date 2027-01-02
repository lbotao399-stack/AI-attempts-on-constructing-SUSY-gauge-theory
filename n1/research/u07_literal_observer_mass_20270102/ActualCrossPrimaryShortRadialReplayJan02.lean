import ActualCorrectedFreshShortRadialGermJan02
import ActualCrossPrimaryAnalyticMinQReplayJan02
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Actual straight radial source locality across primary charts.
Same original local profile, exact real radial micro/coarse
fields on registered physical reads. Taylor grade requires
equality of the genuine germ near zero AND its endpoint at 1;
germ equality alone does not give the actual remainder. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualReplicaPlaquette851
open scoped BigOperators Topology
open Filter
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

/-- Fixed actual axial frame on the literal argument supports,
coarse links outside Cargs retain original V, not fabricated
unit geometry. Compare only requested real physical reads. -/
theorem actualCrossRadialCoarseReadJan02(V V':Config M.val)
    (g g':Site M.val→SU2)(Cargs:Finset (Link M.val))(s:ℝ)
    (e:Link M.val)(hV:V e=V' e)
    (hg:e∈Cargs→g e.1=g' e.1∧g (advance e.1 e.2)=g' (advance e.1 e.2)):
    actualCorrectedRadialCoarseJan02 V g Cargs s e=
      actualCorrectedRadialCoarseJan02 V' g' Cargs s e:=by
  unfold actualCorrectedRadialCoarseJan02
  by_cases he:e∈Cargs
  · rw [if_pos he,if_pos he,hV,(hg he).1,(hg he).2]
  · simp [he,hV]

/-- Actual signed radial fine link: on complete source reads
use the original held relative a^an, not the standardized z;
the copied factor is one actual radial V parent. On other
genuine queries use the unchanged actual Uan operand. -/
theorem actualCrossRadialFineReadJan02(Uan Uan':Config N.val)(Vr Vr':Config M.val)
    (L:ℕ)(fineRead Fargs:Finset (Link N.val))(a a':Link N.val×Fin 3→ℝ)(s:ℝ)
    (e:Link N.val)(hU:e∉fineRead→Uan e=Uan' e)
    (hV:e∈fineRead→centeredReplica L Vr e=centeredReplica L Vr' e)
    (ha:e∈fineRead→e∈Fargs→∀c,a (e,c)=a' (e,c)):
    actualCorrectedRadialFineJan02 Uan Vr L fineRead Fargs a s e=
      actualCorrectedRadialFineJan02 Uan' Vr' L fineRead Fargs a' s e:=by
  unfold actualCorrectedRadialFineJan02
  by_cases he:e∈fineRead
  · rw [if_pos he,if_pos he,hV he]
    by_cases hf:e∈Fargs
    · rw [if_pos hf,if_pos hf]
      congr 2
      funext c
      exact ha he hf c
    · simp [hf]
  · simp [he,hU he]

/-- Same original unmasked radial physical energy at germ and
at endpoint, one actual endpoint profile. In a zero-profile
branch no radial calculation needed. On live profile the
actual protected chart donor supplies both required reads. -/
theorem actualCrossClassicalGradedMayerLocalJan02(f f':ℝ→ℂ)
    (β:ℂ)(outer:ℝ)(ζ:ℂ)
    (hG:outer≠0→f=ᶠ[𝓝 0]f')
    (h1:outer≠0→f 1=f' 1):
    actualCorrectedRadialClassicalMayerJan02 f β outer ζ=
      actualCorrectedRadialClassicalMayerJan02 f' β outer ζ:=by
  unfold actualCorrectedRadialClassicalMayerJan02
  by_cases ho:outer=0
  · simp [ho]
  · simp only [ho,if_false]
    have hT:∀n,actualOldShortTaylor432 f n=actualOldShortTaylor432 f' n:=by
      intro n
      unfold actualOldShortTaylor432
      rw [(hG ho).iteratedDeriv_eq n]
    have hR:actualOldShortRemainder432 f 4=actualOldShortRemainder432 f' 4:=by
      unfold actualOldShortRemainder432
      rw [h1 ho]
      simp_rw [hT]
    congr 1
    funext i
    fin_cases i
    · simp [actualOldClassicalShortGrade432,hT]
    · simp [actualOldClassicalShortGrade432,hT]
    · simp [actualOldClassicalShortGrade432,hT,hR]

/-- Same exact unscaled short exponent grades for det/Haar/C2.
This is again one graded Mayer, not products of grades. -/
theorem actualCrossUnscaledGradedMayerLocalJan02(f f':ℝ→ℂ)
    (outer:ℝ)(ζ:ℂ)
    (hG:f=ᶠ[𝓝 0]f')(h1:f 1=f' 1):
    actualOldGradedShortMayer432 (actualOldUnscaledShortGrade432 f outer) ζ=
      actualOldGradedShortMayer432 (actualOldUnscaledShortGrade432 f' outer) ζ:=by
  have hT:∀n,actualOldShortTaylor432 f n=actualOldShortTaylor432 f' n:=by
    intro n
    unfold actualOldShortTaylor432
    rw [hG.iteratedDeriv_eq n]
  have hR:actualOldShortRemainder432 f 2=actualOldShortRemainder432 f' 2:=by
    unfold actualOldShortRemainder432
    rw [h1]
    simp_rw [hT]
  congr 1
  funext i
  fin_cases i
  · rfl
  · simp [actualOldUnscaledShortGrade432,hT]
  · simp [actualOldUnscaledShortGrade432,hR]

end
end Step17Source.Occupied.Marked
