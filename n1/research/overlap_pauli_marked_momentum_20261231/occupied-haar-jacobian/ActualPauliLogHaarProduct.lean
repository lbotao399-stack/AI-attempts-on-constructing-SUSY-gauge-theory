import ActualPauliCapHaar
import ActualRelativeLogHaar

/-! Exact finite independent BARE Haar log measure, in the same
V-independent source used in ActualRelativeLogHaar. This does not
claim independence after actual Wilson/fermionic weight. -/
namespace Step17Source.Occupied.HardTwo
noncomputable section
open Classical Matrix Complex MeasureTheory Set
open scoped BigOperators ENNReal Topology Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
local instance : MeasurableSpace (selfAdjoint Mat2) := borel _
local instance : BorelSpace (selfAdjoint Mat2) := ⟨rfl⟩
variable (N:ℕ+)

def pauliFieldRead (X:HermitianField N) : FreeIndex N→P3 :=
  fun e=>pauliRead ((X e:selfAdjoint Mat2):Mat2)

def actualPauliProductHaar : Measure (FreeIndex N→P3) :=
  Measure.pi fun _=>(volume.restrict sourceLieCap).withDensity pauliHaarDensity

theorem pauliRead_continuous : Continuous pauliRead := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [pauliRead] <;> fun_prop

theorem pauliFieldRead_measurable : Measurable (pauliFieldRead N) :=
  measurable_pi_iff.mpr fun e=>(pauliRead_continuous.comp
    (continuous_subtype_val.comp (continuous_apply e))).measurable

theorem actualRelativeCap_pi :
    actualRelativeCap N=Set.univ.pi (fun _ : FreeIndex N=>sourceChordCap) := by
  ext Y
  simp [actualRelativeCap,sourceChordCap]

theorem actual_free_cap_product :
    (freeMeasure N).restrict (actualRelativeCap N) =
      Measure.pi (fun _ : FreeIndex N=>Paper.haar.restrict sourceChordCap) := by
  rw [actualRelativeCap_pi,freeMeasure,Measure.restrict_pi_pi]

/-- The exact Pauli coordinate of the earlier actual principal-field
pushforward, with zero extension only outside the original cap. -/
theorem actual_logHaar_pauli_product :
    Measure.map (pauliFieldRead N) (logHaar N)=actualPauliProductHaar N := by
  unfold logHaar actualPauliProductHaar
  rw [Measure.map_map (pauliFieldRead_measurable N) (principalField_measurable N)]
  have ha : (pauliFieldRead N∘principalField N) =ᵐ[(freeMeasure N).restrict (actualRelativeCap N)]
      (fun (Y:FreeField N) e=>physicalPauliLog (Y e)) := by
    filter_upwards [ae_restrict_mem (actualRelativeCap_measurable N)] with Y hY
    funext e
    change pauliRead (((principalField N Y e:selfAdjoint Mat2):Mat2))=physicalPauliLog (Y e)
    rw [principalField_at N Y hY]
    exact (physicalPauliLog_principal (Y e) (actual_relative_strict_unit N Y hY e)).2.symm
  rw [Measure.map_congr ha,actual_free_cap_product]
  haveI hFin : ∀ e : FreeIndex N, IsFiniteMeasure
      ((Paper.haar.restrict sourceChordCap).map physicalPauliLog) := fun _=>inferInstance
  rw [Measure.pi_map_pi (fun (_ : FreeIndex N)=>physicalPauliLog_measurable.aemeasurable)]
  exact congrArg Measure.pi (funext fun _=>actual_SU2_supported_pauli_haar)

end
end Step17Source.Occupied.HardTwo
