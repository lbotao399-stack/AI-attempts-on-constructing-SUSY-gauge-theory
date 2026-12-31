import ActualOldSharpNativeCloverReflectPaths432

/-! Actual original fundamental four-leaf clover under each
native coordinate reflection. A reflected plane direction
reverses the four true based leaf orientations with a fixed
label permutation; transverse reflection preserves orientation.
No replacement by a single plaquette or weak-field jet.
Source-only. -/
namespace XuGap
noncomputable section
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 SeaTranslations
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]

theorem actualOldCloverLeafClosed432(x:Site n)(i j l:Fin 4):
    actualOldCloverEnd432 x (cloverLeaves i j l)=x:=by
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    simp [actualOldCloverEnd432,cloverLeaves,move,advance,retreat] <;> abel

def actualOldCloverMirrorFirstPerm432:Equiv.Perm (Fin 4):=
  (Equiv.swap 0 1).trans (Equiv.swap 2 3)

def actualOldCloverMirrorSecondPerm432:Equiv.Perm (Fin 4):=
  (Equiv.swap 0 3).trans (Equiv.swap 1 2)

theorem actualOldCloverLeafMirrorFirst432(i j:Fin 4)(h:i≠j)(l:Fin 4):
    (cloverLeaves i j l).map (actualOldCloverMirrorLetter432 i)=
      (cloverLeaves i j (actualOldCloverMirrorFirstPerm432 l)).reverse.map actualOldCloverInverseLetter432:=by
  fin_cases l <;> simp [cloverLeaves,actualOldCloverMirrorFirstPerm432,actualOldCloverMirrorLetter432,
    actualOldCloverInverseLetter432,h,h.symm,Equiv.swap_apply_def]

theorem actualOldCloverLeafMirrorSecond432(i j:Fin 4)(h:i≠j)(l:Fin 4):
    (cloverLeaves i j l).map (actualOldCloverMirrorLetter432 j)=
      (cloverLeaves i j (actualOldCloverMirrorSecondPerm432 l)).reverse.map actualOldCloverInverseLetter432:=by
  fin_cases l <;> simp [cloverLeaves,actualOldCloverMirrorSecondPerm432,actualOldCloverMirrorLetter432,
    actualOldCloverInverseLetter432,h,h.symm,Equiv.swap_apply_def]

theorem actualOldCloverLeafMirrorNeither432(i j μ:Fin 4)(hi:i≠μ)(hj:j≠μ)(l:Fin 4):
    (cloverLeaves i j l).map (actualOldCloverMirrorLetter432 μ)=cloverLeaves i j l:=by
  fin_cases l <;> simp [cloverLeaves,actualOldCloverMirrorLetter432,hi,hj]

theorem actualOldCloverReverseLeafRead432(U:Config n)(x:Site n)(i j l:Fin 4):
    holonomy U x ((cloverLeaves i j l).reverse.map actualOldCloverInverseLetter432)=
      star (holonomy U x (cloverLeaves i j l)):=by
  have h:=(actualOldCloverReverseEndRead432 U x (cloverLeaves i j l)).2
  rwa [actualOldCloverLeafClosed432] at h

theorem actualOldCloverReflectFirst432(U:Config n)(x:Site n)(i j:Fin 4)(h:i≠j):
    clover (mirrored i U) x i j= -clover U (reverseSite i x) i j:=by
  unfold clover
  simp_rw [actualOldHolonomyMirror432,actualOldCloverLeafMirrorFirst432 i j h,
    actualOldCloverReverseLeafRead432,star_star]
  have he(l:Fin 4):star (holonomy U (reverseSite i x) (cloverLeaves i j (actualOldCloverMirrorFirstPerm432 l)))-
    holonomy U (reverseSite i x) (cloverLeaves i j (actualOldCloverMirrorFirstPerm432 l))=
    -(holonomy U (reverseSite i x) (cloverLeaves i j (actualOldCloverMirrorFirstPerm432 l))-
      star (holonomy U (reverseSite i x) (cloverLeaves i j (actualOldCloverMirrorFirstPerm432 l)))):=by abel
  simp_rw [he,Finset.sum_neg_distrib,smul_neg]
  rw [Equiv.sum_comp actualOldCloverMirrorFirstPerm432]

theorem actualOldCloverReflectSecond432(U:Config n)(x:Site n)(i j:Fin 4)(h:i≠j):
    clover (mirrored j U) x i j= -clover U (reverseSite j x) i j:=by
  unfold clover
  simp_rw [actualOldHolonomyMirror432,actualOldCloverLeafMirrorSecond432 i j h,
    actualOldCloverReverseLeafRead432,star_star]
  have he(l:Fin 4):star (holonomy U (reverseSite j x) (cloverLeaves i j (actualOldCloverMirrorSecondPerm432 l)))-
    holonomy U (reverseSite j x) (cloverLeaves i j (actualOldCloverMirrorSecondPerm432 l))=
    -(holonomy U (reverseSite j x) (cloverLeaves i j (actualOldCloverMirrorSecondPerm432 l))-
      star (holonomy U (reverseSite j x) (cloverLeaves i j (actualOldCloverMirrorSecondPerm432 l)))):=by abel
  simp_rw [he,Finset.sum_neg_distrib,smul_neg]
  rw [Equiv.sum_comp actualOldCloverMirrorSecondPerm432]

theorem actualOldCloverReflectNeither432(U:Config n)(x:Site n)(i j μ:Fin 4)(hi:i≠μ)(hj:j≠μ):
    clover (mirrored μ U) x i j=clover U (reverseSite μ x) i j:=by
  simp only [clover,actualOldHolonomyMirror432,actualOldCloverLeafMirrorNeither432 i j μ hi hj]

end
end XuGap
