import SelectedSector.Common

/-! The insertion is the literal conjugated reversed word followed
by the ket. Use weak commutation of the central projections through
the original field graphs. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


variable {H ι Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {F : ContinuumFields S.resolution ι} [MeasurableSpace Λ]
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {U : JointSpectrum Y} (D : ContinuumFields U.resolution ι)

def folded (p q : List (ActualGroundAtom F)) : List (ActualGroundAtom F) :=
  p.reverse.map ActualGroundAtom.back ++ q

theorem folded_value (hd : D.conjugate = F.conjugate)
    (p q : List (ActualGroundAtom F)) :
    value D (folded p q) =
      (actualSectorsWordBack D (words D p) (D.word (words D q)):Y) := by
  have h : (p.reverse.map ActualGroundAtom.back).map (atom D) =
      (p.map (atom D)).reverse.map ActualGroundAtom.back := by
    simp only [List.map_reverse,List.map_map,Function.comp_def,atom,ActualGroundAtom.back,hd]
  rw [value_act,folded,List.map_append,h,actualGroundAtomAct_append,
    actualGroundAtomBack_reverse,Module.End.mul_apply]
  exact congrArg (fun u => (actualSectorsWordBack D (words D p) u:Y))
    (actualSectorsWord_vacuum D (words D q))

theorem folded_inner (hd : D.conjugate = F.conjugate) (p q : List (ActualGroundAtom F)) :
    ⟪(D.vacuum:Y),value D (folded p q)⟫_ℂ = ⟪value D p,value D q⟫_ℂ := by
  rw [folded_value D hd,←actualSectorsWord_formal,actualSectorsWord_vacuum]
  rfl

theorem folded_graph (p q : List (ActualGroundAtom F)) (X : H →L[ℂ] H)
    (hX : GraphComm S.resolution.dense (F.fields univ) X) :
    ⟪X F.vacuum,value F (folded p q)⟫_ℂ = ⟪X (value F p),value F q⟫_ℂ := by
  rw [folded_value F rfl]
  have h := actualSectorsWord_weakComm F X hX (words F p) (F.word (words F q)) F.vacuum
  rw [actualSectorsWord_vacuum] at h
  simpa only [inner_conj_symm] using (congrArg conj h.symm)

#print axioms XuGap.SelectedSector.folded
#print axioms XuGap.SelectedSector.folded_value
#print axioms XuGap.SelectedSector.folded_inner
#print axioms XuGap.SelectedSector.folded_graph
end XuGap.SelectedSector
