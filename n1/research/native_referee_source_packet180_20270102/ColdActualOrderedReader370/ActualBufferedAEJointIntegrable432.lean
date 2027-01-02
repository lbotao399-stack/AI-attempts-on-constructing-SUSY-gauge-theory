import ActualBufferedSameDrawRelay432
/-! Exact actual original AE same-draw marked relay using original
kernel, integrated carrier and stove identity. Actual eligible
forest geometry and original mark support give true HRead, and
the same carrier envelope gives joint marked Integrable. No all-
orbit RelayZ, separate fit or independent normalization. -/
namespace Paper
open YM YM.CF YM.CF.Cube YM.CF.Lat YM.CF.Dial YM.CF.Skye YM.CF.Scree YM.CF.Pastry YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Brace YM.CF.Spire YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Pec YM.CF.Kennel YM.CF.Laic YM.CF.Nacre YM.CF.Font YM.CF.Cascade YM.CF.Rush YM.CF.Drapes YM.CF.Vault YM.CF.Buffered YM.CF.Buffered.Advance YM.Tree YM.Lattice YM.RG YM.Wilson YM.Push.SectorMeasure MeasureTheory Matrix Function
open scoped Classical BigOperators InnerProductSpace Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
set_option maxHeartbeats 1300000
local instance (N:Side):MeasurableSpace (Phys N→L[ℂ]ℂ):=borel _
local instance (N:Side):BorelSpace (Phys N→L[ℂ]ℂ):=⟨rfl⟩
variable {M H B L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}
variable {P:Grasp Y B e}{G:Ratio (Scree.mid M B) (Scree.mid H B)}
local notation "Nc"=>Scree.mid M B
local notation "Nf"=>Scree.mid H B
variable {R:GramM (Scree.mid M B)}{A:Loom (Scree.mid M B)}{X:GramM (Scree.mid H B)}{A':Loom (Scree.mid H B)}{T:StepData (More (Scree.mid M B)) (More (Scree.mid H B))}
variable {q:YM.Push.SectorMeasure.Chi}{d:ℝ}{Q:Op SU.Slot}
theorem actualBufferedReadJointIntegrable432
    (ht:Integrable (fun z:Orbit Nc×Orbit Nf=>integrated P A X A' G T q d Q z.1 z.2) ((city Nc).prod (city Nf)))(hA:Measurable A)
    (f:Mark Nc){S:Support (More Nc)}{b:Bool}(hf:AtSupport b S f):
    Integrable (fun z:Orbit Nc×Orbit Nf=>actualBufferedNativeLetterRead432 Nc (f (drawn A z.1))
      (integrated P A X A' G T q d Q z.1 z.2)) ((city Nc).prod (city Nf)):=by
  let K:=fun v:Orbit Nc=>actualBufferedNativeLetterRead432 Nc (f (drawn A v))
  have hE:Envelope K:=actualPaperNativeEnvelopeComp432 _
    (Env.along hf.env (drawn_m A hA)) _ (actualBufferedNativeLetterReadContinuous432 Nc)
  let I:=fun z:Orbit Nc×Orbit Nf=>integrated P A X A' G T q d Q z.1 z.2
  obtain ⟨C,hC⟩:=hE.cost
  have hC':Integrable (fun z=>C*‖I z‖) ((city Nc).prod (city Nf)):=ht.norm.const_mul C
  have hK:Measurable (fun z:Orbit Nc×Orbit Nf=>K z.1):=hE.meas.comp measurable_fst
  have hI:Integrable I ((city Nc).prod (city Nf)):=ht
  apply hC'.mono'
  · exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hK.aestronglyMeasurable.prodMk hI.aestronglyMeasurable)
  · exact Filter.Eventually.of_forall (fun z=>((K z.1).le_opNorm (I z)).trans
      (mul_le_mul_of_nonneg_right (hC z.1) (norm_nonneg _)))

end
end Paper
#print axioms Paper.actualBufferedReadJointIntegrable432
