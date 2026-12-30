import ThermalWords.Congruence
import ThermalWords.SoftRead

/-! The soft vacuum is a strictly positive real number at every link field, without an admissibility assumption. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1PolaritySpectralU01
open TwistedVacuum PairedWords
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open XuGap.ActualU1PolarityConvergenceU01 XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU2GWAlgebra XuGap.ActualU2SpinReality
variable {n : ℕ} [NeZero n] {U : Config n} {β u m : ℝ}
open XuGap.ActualU2VacuumSign XuGap.ActualU2JDet
open XuGap.ActualU2PfaffianBinomial XuGap.OriginalMeasure
open LatticeGap LatticeDag.Exchange

theorem local_one (U : Config n) (u m : ℝ) :
    softValue (1 : Config n → Obs n) u m U = localVacuum U u m := by
  have g := berezinOf_mon (charge * withMass (smooth U u) m) []
  simp only [mon,List.map_nil,List.prod_nil] at g
  unfold softValue Tested
  rw [Pi.one_apply,g]
  unfold localVacuum pfaffianOrdered
  congr 1
  funext i
  exact Fin.elim0 i

theorem local_path (U : Config n) (u : ℝ) : Continuous (localVacuum U u) := by
  let f (x : ℝ) := withMass (smooth U u) x
  have hf : Continuous f := by unfold f withMass; fun_prop
  have g : Continuous (fun m => berezinOf (charge * f m) (1:Obs n)) :=
    (berezin_smooth _).continuous.comp hf
  exact g.congr fun x => local_one U u x

theorem local_pos (he : Even n) (U : Config n) (u : ℝ) (hm : 0 ≤ m) (h1 : m ≤ 1) :
    0 < (localVacuum U u m).re := by
  let f := fun x => (localVacuum U u x).re
  have hf : Continuous f := Complex.continuous_re.comp (local_path U u)
  have h : f 1 = 1 := by
    simp only [f,localVacuum,withMass,Complex.ofReal_one,sub_self,Complex.ofReal_zero,
      zero_smul,one_smul,add_zero,mul_one,charge_orientation he,Complex.one_re]
  by_contra! h0
  obtain ⟨t,ht,hv⟩ := intermediate_value_Icc h1 hf.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f m) (f 1) from ⟨h0,by rw [h]; norm_num⟩)
  apply local_nonzero he U u (hm.trans ht.1) ht.2
  exact Complex.ext hv (local_im U u t)

#print axioms ThermalWords.local_one
#print axioms ThermalWords.local_path
#print axioms ThermalWords.local_pos

end ThermalWords
end
