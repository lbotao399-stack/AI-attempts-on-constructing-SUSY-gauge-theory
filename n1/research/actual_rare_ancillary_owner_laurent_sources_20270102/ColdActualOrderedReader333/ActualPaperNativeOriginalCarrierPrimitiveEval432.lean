import ActualPaperNativeOriginalCarrierLinearMap432
/-! Concrete primitive fixed-geometry envelope for the actual
original integrated carrier. The original density, ticketT and
inverse chargeA are named explicitly; no assumed hRead or operator
map is supplied. Girt.Quay.heat_c and Girt.Lane.tidesR are the
original finite compact-envelope donors (their full native closure
is separate). -/
namespace Paper
open YM YM.CF YM.CF.Cube YM.CF.Lat YM.CF.Dial YM.CF.Skye YM.CF.Scree YM.CF.Pastry YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Brace YM.CF.Spire YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Pec YM.CF.Kennel YM.CF.Laic YM.CF.Nacre YM.CF.Font YM.CF.Cascade YM.CF.Rush YM.CF.Drapes YM.Tree YM.CF.Vault YM.Lattice YM.RG YM.Wilson MeasureTheory
open scoped Classical BigOperators InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option Elab.async false
variable {m C B:Side}{j:ℕ}
local notation "N₀"=>Scree.mid m B
local notation "N₁"=>Scree.mid C B
local notation "Ω"=>Orbit N₀×Orbit N₁

def actualPaperNativeOriginalCarrierCoil432
    (A:Loom N₀)(A':Loom N₁)(G:Ratio N₀ N₁)(q:YM.Push.SectorMeasure.Chi)(d:ℝ)
    (F:Forest (ratio G))(z:Ω):YM.CF.Peaks.Coil N₀ N₁:=
  unionP (seine G F q d (A' z.2) (A z.1),A z.1)
def actualPaperNativeOriginalCarrierTicket432
    (j:ℕ)(A:Loom N₀)(R':GramM N₁)(A':Loom N₁)(G:Ratio N₀ N₁)(q:YM.Push.SectorMeasure.Chi)(d:ℝ)
    (F:Forest (ratio G))(z:Ω):Op (Iota G):=
  ticketT (YM.CF.Vault.Thread j) true R'.J.M G (actualPaperNativeOriginalCarrierCoil432 A A' G q d F z)
def actualPaperNativeOriginalCarrierChargeInv432
    (j:ℕ)(A:Loom N₀)(R':GramM N₁)(A':Loom N₁)(G:Ratio N₀ N₁)(q:YM.Push.SectorMeasure.Chi)(d:ℝ)
    (F:Forest (ratio G))(z:Ω):ℂ:=
  (sect0 G*chargeA (YM.CF.Vault.Thread j) G R'.J.M (actualPaperNativeOriginalCarrierCoil432 A A' G q d F z))⁻¹
theorem actualPaperNativeOriginalCarrierPrimitiveEval432
    (j:ℕ)(A:Loom N₀)(R':GramM N₁)(A':Loom N₁)(G:Ratio N₀ N₁)
    (T:StepData (More N₀) (More N₁))(q:YM.Push.SectorMeasure.Chi)(d:ℝ)(Q:Op SU.Slot)
    (F:Forest (ratio G))(v:Phys N₁)(z:Ω):
    actualPaperNativeOriginalCarrierCLM432 (j:=j) A R' A' G T q d Q F z.1 z.2 v=
      (T.density R'.beta z.2.1 z.1.1) •
      actualPaperNativeOriginalScaleZCLM432 N₀ Q
        (actualPaperNativeOriginalCarrierChargeInv432 (j:=j) A R' A' G q d F z •
          pailL (patchQ G) (reefS G true)
            (acts (quant (actualPaperNativeOriginalCarrierTicket432 (j:=j) A R' A' G q d F z))
              (cartsL (switchG G).symm v)))  :=by
  unfold actualPaperNativeOriginalCarrierCLM432
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,actualPaperNativeOriginalFireCLM432,actualPaperNativeOriginalCarrierCoil432,actualPaperNativeOriginalCarrierTicket432,actualPaperNativeOriginalCarrierChargeInv432,cartsL]
end
end Paper
#print axioms Paper.actualPaperNativeOriginalCarrierPrimitiveEval432
