import SelectedSector.EndpointLaw
import SelectedSector.InsertedDerivative
import SelectedSector.FluxMassless

/-! The common Wilson constant cancels before differentiation.
Both conditional means use one endpoint. The derivative is in
the bare inverse coupling, with the physical side unchanged. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open LatticeGap LatticeDag.Energy ActualFiniteSU2OverlapU01 Recon.Partition
open ActualU1GaugeAdmissionU01 ActualU1GaugeContinuityU01

variable (fam : CouplingFamily) (i N : ℕ) (δ : ℝ)

theorem endpoint_ratio :
    ratio ((fam.tr fam.lo).size i N) =
      fun b => (endpointP fam i N).realTilt ((fam.tr fam.hi).β i N-b) /
        (endpointA fam i N).realTilt ((fam.tr fam.hi).β i N-b) := by
  funext b
  let g := (fam.tr fam.lo).lattice i N
  let β := (fam.tr fam.hi).β i N
  have a := ordinary_tilt_real g ((fam.tr fam.hi).β_nonneg i N) (β-b)
  have p := periodic_tilt_real g β (β-b)
  change (denominator (n:=g.n) (β-(β-b)) 0).re = _ at a
  rw [sub_sub_cancel] at a p
  change (Magnetic.vacuum g.n b 0).re / (denominator (n:=g.n) b 0).re = _
  rw [p,a,mul_div_mul_left _ _ (Real.exp_pos _).ne']
  rfl

theorem endpoint_positive :
    0 < (endpointA fam i N).realTilt (endpointStep fam i N δ) ∧
    0 < (endpointP fam i N).realTilt (endpointStep fam i N δ) := by
  have a := (ZA_eq fam δ i N).1
  have p := ZP_positive fam δ i N
  rw [endpoint_A] at a
  rw [endpoint_P] at p
  have h : 0 ≤ wilsonConstant fam i N δ := (Real.exp_pos _).le
  exact ⟨pos_of_mul_pos_right a h,pos_of_mul_pos_right p h⟩

def PlaquetteLaw.average {n : ℕ} (p : PlaquetteLaw n) (t : ℝ) :=
  p.reading 1 t / p.realTilt t

theorem endpoint_derivative :
    logDeriv (ratio ((fam.tr δ).size i N)) ((fam.tr δ).β i N) =
      (endpointA fam i N).average (endpointStep fam i N δ) -
        (endpointP fam i N).average (endpointStep fam i N δ) := by
  let x := (fam.tr δ).β i N
  let b := (fam.tr fam.hi).β i N
  let f (x : ℝ) := b-x
  have df : HasDerivAt f (-1) x := (hasDerivAt_id' x).const_sub b
  let P := endpointP fam i N
  let A := endpointA fam i N
  have dp := (P.tilt_derivative (f x)).comp x df
  have da := (A.tilt_derivative (f x)).comp x df
  obtain ⟨ap,pp⟩ := endpoint_positive fam i N δ
  rw [ratio_congr (size_common fam δ fam.lo i N),endpoint_ratio]
  change logDeriv (fun u => (P.realTilt ∘ f) u / (A.realTilt ∘ f) u) x =
    A.average (f x) - P.average (f x)
  rw [logDeriv_div x pp.ne' ap.ne' dp.differentiableAt da.differentiableAt,
    logDeriv_apply,logDeriv_apply,dp.deriv,da.deriv]
  simp only [Function.comp_apply,PlaquetteLaw.average]
  ring

theorem endpoint_energy :
    energy (fam.tr δ) i N = 3 / (4 * Real.pi ^ 2) *
      ((endpointP fam i N).average (endpointStep fam i N δ) -
       (endpointA fam i N).average (endpointStep fam i N δ)) /
        (fam.tr fam.lo).side i ^ 4 := by
  rw [energy,endpoint_derivative,fam.side_common δ fam.lo]
  ring

#print axioms XuGap.SelectedSector.endpoint_ratio
#print axioms XuGap.SelectedSector.endpoint_positive
#print axioms XuGap.SelectedSector.PlaquetteLaw.average
#print axioms XuGap.SelectedSector.endpoint_derivative
#print axioms XuGap.SelectedSector.endpoint_energy
end XuGap.SelectedSector
