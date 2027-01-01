import ActualOldNativeSignedAPPhase432
import ActualOldSharpOddPlaneRawRead432

/-! Literal Insertions P7/2 affine radial unit-edge direction
on the true assigned-root lift. Signed coordinate transform
maps the oriented edge integral exactly; negative read is
the original stored predecessor and minus Lie coordinate,
with no continuum mesh approximation. Source-only. -/
namespace Step17Source.Occupied.Marked
noncomputable section
open scoped BigOperators
abbrev ActualOldLiftedColorCurvature432:=Fin 4→Fin 4→Fin 3→ℝ
abbrev ActualOldLiftedPosition432:=Fin 4→ℝ

def actualOldLiftedSign432(h:ActualFirstSignedChannel432)(i:Fin 4):ℝ:=
  if h.2 i then 1 else -1

def actualOldLiftedSignedPosition432(h:ActualFirstSignedChannel432)
    (z:ActualOldLiftedPosition432):ActualOldLiftedPosition432:=
  fun j=>actualOldLiftedSign432 h (h.1.symm j)*z (h.1.symm j)

def actualOldLiftedCurvaturePull432(h:ActualFirstSignedChannel432)
    (B:ActualOldLiftedColorCurvature432):ActualOldLiftedColorCurvature432:=
  fun i j a=>actualOldLiftedSign432 h i*actualOldLiftedSign432 h j*B (h.1 i) (h.1 j) a

def actualOldLiftedRadialEdge432(B:ActualOldLiftedColorCurvature432)
    (z:ActualOldLiftedPosition432)(μ:Fin 4)(a:Fin 3):ℝ:=
  (1/2)*∑ρ:Fin 4,z ρ*B ρ μ a

theorem actualOldLiftedSignedPositionCoord432(h:ActualFirstSignedChannel432)
    (z:ActualOldLiftedPosition432)(i:Fin 4):
    actualOldLiftedSignedPosition432 h z (h.1 i)=actualOldLiftedSign432 h i*z i:=by
  simp [actualOldLiftedSignedPosition432]

theorem actualOldLiftedRadialEdgePull432(h:ActualFirstSignedChannel432)
    (B:ActualOldLiftedColorCurvature432)(z:ActualOldLiftedPosition432)(μ:Fin 4)(a:Fin 3):
    actualOldLiftedRadialEdge432 (actualOldLiftedCurvaturePull432 h B) z μ a=
      actualOldLiftedSign432 h μ*
        actualOldLiftedRadialEdge432 B (actualOldLiftedSignedPosition432 h z) (h.1 μ) a:=by
  unfold actualOldLiftedRadialEdge432
  rw [←Equiv.sum_comp h.1
    (fun j=>actualOldLiftedSignedPosition432 h z j*B j (h.1 μ) a)]
  simp only [actualOldLiftedCurvaturePull432,actualOldLiftedSignedPositionCoord432]
  simp only [mul_assoc,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

def actualOldLiftedStepVector432(μ:Fin 4):ActualOldLiftedPosition432:=
  fun i=>if i=μ then 1 else 0

theorem actualOldLiftedRadialAlongOwnAxis432(B:ActualOldLiftedColorCurvature432)
    (hDiag:∀μ a,B μ μ a=0)(z:ActualOldLiftedPosition432)(μ:Fin 4)(a:Fin 3)(d:ℝ):
    actualOldLiftedRadialEdge432 B (z+d • actualOldLiftedStepVector432 μ) μ a=
      actualOldLiftedRadialEdge432 B z μ a:=by
  unfold actualOldLiftedRadialEdge432
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases h:i=μ
  · subst i
    simp [hDiag]
  · simp [actualOldLiftedStepVector432,h]

/-- True negative signed physical step reads the opposite
Lie coordinate on the original lower stored predecessor.
At this exact constant curl direction the radial integral
is identical at both endpoints along its own axis. -/
theorem actualOldLiftedRadialNegativeStored432(B:ActualOldLiftedColorCurvature432)
    (hDiag:∀μ a,B μ μ a=0)(z:ActualOldLiftedPosition432)(μ:Fin 4)(a:Fin 3):
    -actualOldLiftedRadialEdge432 B (z-actualOldLiftedStepVector432 μ) μ a=
      -actualOldLiftedRadialEdge432 B z μ a:=by
  rw [sub_eq_add_neg,←neg_one_smul ℝ,
    actualOldLiftedRadialAlongOwnAxis432 B hDiag z μ a (-1)]

theorem actualOldLiftedRadialScaledPull432(h:ActualFirstSignedChannel432)
    (B:ActualOldLiftedColorCurvature432)(z:ActualOldLiftedPosition432)(μ:Fin 4)(a:Fin 3)(t:ℝ):
    t*actualOldLiftedRadialEdge432 (actualOldLiftedCurvaturePull432 h B) z μ a=
      actualOldLiftedSign432 h μ*(t*
        actualOldLiftedRadialEdge432 B (actualOldLiftedSignedPosition432 h z) (h.1 μ) a):=by
  rw [actualOldLiftedRadialEdgePull432]
  ring

end
end Step17Source.Occupied.Marked
