import ActualPaperNativeOriginalScalarReset432

/-! A common numerical scalar shift on both sides of an existing
actual original RelayZ. All constituent linear maps are the original
ones; the physical fields, gauge law, forest and transition kernel
are unchanged. We neither manufacture a relay nor give an arbitrary
different shift to the two sides. -/
namespace Paper
open YM YM.CF YM.CF.Cube YM.CF.Lat YM.CF.Dial YM.CF.Skye YM.CF.Scree YM.CF.Pastry YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Brace YM.CF.Spire YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Pec YM.CF.Kennel YM.CF.Laic YM.CF.Nacre YM.CF.Font YM.CF.Cascade YM.Lattice YM.RG YM.Wilson YM.Tree YM.CF.Rush MeasureTheory
open scoped Classical BigOperators InnerProductSpace ComplexConjugate
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
set_option maxHeartbeats 1200000
variable {n:Side}

theorem actualPaperNativeOriginalScaleZSmul432(Q:Op SU.Slot)(v:Phys n)(c:ℂ):
    scaleZ Q (c • v)=c • scaleZ Q v:=by
  unfold scaleZ
  dsimp only
  rw [map_smul,smul_comm]

variable {M F:Side}
theorem actualPaperNativeOriginalFireSmul432(T:Script Male)(G:Ratio M F)
    (i:Male)(x:Coil M F)(v:Wave (Iota G))(c:ℂ):
    Dial.fire T G i x (c • v)=c • Dial.fire T G i x v:=by
  unfold Dial.fire Dial.effectK
  rw [map_smul,map_smul,smul_comm]

variable {m C B L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}
variable {P:Grasp Y B e}{A:Loom (Scree.mid m B)}
variable {R':GramM (Scree.mid C B)}{A':Loom (Scree.mid C B)}
variable {G:Ratio (Scree.mid m B) (Scree.mid C B)}
variable {T:StepData (More (Scree.mid m B)) (More (Scree.mid C B))}
variable {q:YM.Push.SectorMeasure.Chi}{d:ℝ}{Q:Op SU.Slot}

theorem actualPaperNativeOriginalResetCarrier432(z:ℂ)(F:Forest (ratio G))(V:Orbit (Scree.mid m B))(W:Orbit (Scree.mid C B)):
    carrier P A (actualPaperNativeOriginalScalarReset432 R' z) A' G T q d Q F V W=
      Complex.exp z • carrier P A R' A' G T q d Q F V W:=by
  unfold carrier
  rw [actualPaperNativeOriginalResetDen432]
  simp only [actualPaperNativeOriginalScalarReset432]
  rw [Fock.carts_s,actualPaperNativeOriginalFireSmul432,actualPaperNativeOriginalScaleZSmul432,smul_comm]

theorem actualPaperNativeOriginalResetIntegrated432(z:ℂ)(V:Orbit (Scree.mid m B))(W:Orbit (Scree.mid C B)):
    integrated P A (actualPaperNativeOriginalScalarReset432 R' z) A' G T q d Q V W=
      Complex.exp z • integrated P A R' A' G T q d Q V W:=by
  unfold integrated
  simp_rw [actualPaperNativeOriginalResetCarrier432]
  rw [←Finset.smul_sum,smul_comm]

theorem actualPaperNativeOriginalResetStove432(z:ℂ)(V:Orbit (Scree.mid m B)):
    Scree.stove P A (actualPaperNativeOriginalScalarReset432 R' z) A' G T q d Q V=
      Complex.exp z • Scree.stove P A R' A' G T q d Q V:=by
  unfold Scree.stove
  simp_rw [actualPaperNativeOriginalResetIntegrated432]
  exact integral_smul _ _

variable {R:GramM (Scree.mid m B)}
theorem actualPaperNativeOriginalCommonResetRelay432
    (E:RelayZ R P A R' A' G T q d Q)(z:ℂ):
    RelayZ (actualPaperNativeOriginalScalarReset432 R z) P A
      (actualPaperNativeOriginalScalarReset432 R' z) A' G T q d Q:=by
  refine ⟨?_,?_,?_,E.wheel,E.shape,E.mesh,E.size,E.hot,?_,?_⟩
  · intro V
    rw [actualPaperNativeOriginalResetDen432,actualPaperNativeOriginalResetStove432,E.out]
  · have he:(fun X:Orbit (Scree.mid m B)×Orbit (Scree.mid C B)=>
        integrated P A (actualPaperNativeOriginalScalarReset432 R' z) A' G T q d Q X.1 X.2)=
      fun X=>Complex.exp z • integrated P A R' A' G T q d Q X.1 X.2:=by
        funext X
        exact actualPaperNativeOriginalResetIntegrated432 z X.1 X.2
    rw [he]
    exact E.fed.smul (Complex.exp z)
  · have he:denZ (actualPaperNativeOriginalScalarReset432 R' z) P A'=
      fun W=>Complex.exp z • denZ R' P A' W:=by
        funext W
        exact actualPaperNativeOriginalResetDen432 R' z P A' W
    rw [he]
    exact E.inZ.smul (Complex.exp z)
  · exact E.pays
  · exact E.eligible

end
end Paper
#print axioms Paper.actualPaperNativeOriginalScaleZSmul432
#print axioms Paper.actualPaperNativeOriginalFireSmul432
#print axioms Paper.actualPaperNativeOriginalResetCarrier432
#print axioms Paper.actualPaperNativeOriginalResetIntegrated432
#print axioms Paper.actualPaperNativeOriginalResetStove432
#print axioms Paper.actualPaperNativeOriginalCommonResetRelay432
