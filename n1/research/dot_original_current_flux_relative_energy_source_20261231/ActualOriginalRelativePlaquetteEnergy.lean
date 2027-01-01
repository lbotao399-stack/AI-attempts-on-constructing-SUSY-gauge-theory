import PhysicalSector.Energy
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Literal original A/P relative Wilson plaquette insertion.
The existing physical-sector native derivative is the actual signed
undivided derivative of both finite partition functions. Here we
convert its trace coefficient into the action density (1), with
exactly the common six-plaquettes-per-site constant. No continuum
trace identity, positivity of individual configurations, or fitted
P reference is asserted. -/
noncomputable section
namespace PhysicalSector
open scoped BigOperators
open MeasureTheory LatticeGap LatticeDag.Energy
open XuGap.ActualFiniteSU2OverlapU01
variable {n:ℕ}[NeZero n]

def originalPlaquetteAction (p:Config n→Site n→Fin 4→Fin 4→Mat2)
    (U:Config n):ℂ:=
  ∑x:Site n,∑μ:Fin 4,∑ν:Fin 4,
    if μ<ν then 1-(traceReal (p U x μ ν):ℂ)/2 else 0

theorem originalPlaquetteAction_eq (p:Config n→Site n→Fin 4→Fin 4→Mat2)
    (U:Config n):
    originalPlaquetteAction p U=(6:ℂ)*(Fintype.card (Site n):ℂ)-coefficient p U:=by
  unfold originalPlaquetteAction coefficient
  have h (x:Site n)(μ ν:Fin 4):
      (if μ<ν then 1-(traceReal (p U x μ ν):ℂ)/2 else 0)=
        (if μ<ν then (1:ℂ) else 0) -
        (if μ<ν then (traceReal (p U x μ ν):ℂ)/2 else 0):=by
    split_ifs <;> simp
  simp_rw [h,Finset.sum_sub_distrib]
  have h6: (∑μ:Fin 4,∑ν:Fin 4,if μ<ν then (1:ℂ) else 0)=6:=by
    norm_num [Fin.sum_univ_four]
  simp_rw [h6]
  simp [mul_comm]

def originalActionNumeratorA (β:ℝ):ℂ:=
  ∫U:Config n,originalPlaquetteAction plaquette U*
    ((gaugeDensity β U:ℂ)*vacuum U 0) ∂linkMeasure n

def originalActionNumeratorP (β:ℝ):ℂ:=
  ∫U:Config n,originalPlaquetteAction plaquetteP U*
    ((Magnetic.gaugeDensity β U:ℂ)*Magnetic.berezin U 0 1) ∂linkMeasure n

/-- Exact undivided A/P action insertion identity. Both bare
partition functions remain the original native functions, so
the common volume coefficient cancels in their relative derivative. -/
theorem originalActionNumeratorA_eq (β:ℝ):
    originalActionNumeratorA (n:=n) β =
      ((6:ℂ)*(Fintype.card (Site n):ℂ))*zA n β-deriv (zA n) (β:ℂ):=by
  obtain ⟨hA0,_,h0,_⟩ := real_moments n 0 β
  obtain ⟨hA1,_,h1,_⟩ := real_moments n 1 β
  simp only [pow_zero,one_mul,iteratedDeriv_zero] at hA0 h0
  simp only [pow_one,iteratedDeriv_one] at hA1 h1
  unfold originalActionNumeratorA
  simp_rw [originalPlaquetteAction_eq,sub_mul]
  rw [integral_sub (hA0.const_mul _) hA1,integral_const_mul,←h0,←h1]

theorem originalActionNumeratorP_eq (β:ℝ):
    originalActionNumeratorP (n:=n) β =
      ((6:ℂ)*(Fintype.card (Site n):ℂ))*zP n β-deriv (zP n) (β:ℂ):=by
  obtain ⟨_,hP0,_,h0⟩ := real_moments n 0 β
  obtain ⟨_,hP1,_,h1⟩ := real_moments n 1 β
  simp only [pow_zero,one_mul,iteratedDeriv_zero] at hP0 h0
  simp only [pow_one,iteratedDeriv_one] at hP1 h1
  unfold originalActionNumeratorP
  simp_rw [originalPlaquetteAction_eq,sub_mul]
  rw [integral_sub (hP0.const_mul _) hP1,integral_const_mul,←h0,←h1]

/-- The exact native finite energy is the relative original
Wilson plaquette expectation with coefficient +3/(4π²). This
only divides the two total physical partition functions, not
any per-configuration Pfaffian. -/
theorem originalEnergyRelativeAction (tr:Trajectory)(i N:ℕ):
    let n:=tr.size i N
    let β:=tr.β i N
    energy tr i N =
      (3/(4*Real.pi^2)) *
       ((originalActionNumeratorP (n:=n) β).re/(zP n β).re -
        (originalActionNumeratorA (n:=n) β).re/(zA n β).re) /
          tr.side i^4:=by
  intro n β
  obtain ⟨hA,hP⟩ := real_positive (tr.lattice i N) β
  rw [energy,(ratio_derivative (tr.lattice i N) β).2.2,
    originalActionNumeratorP_eq,originalActionNumeratorA_eq]
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofNat_re,Complex.ofNat_im,
    Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,zero_add]
  field_simp [hA.ne',hP.ne',Real.pi_ne_zero,(tr.side_pos i).ne']
  <;> ring

/-- The actual relative action is divided only by the A vacuum.
This is Vacuum §4 D=w_P−rω, at the finite cutoff. -/
def originalRelativeAction (tr:Trajectory)(i N:ℕ):ℝ:=
  let n:=tr.size i N
  let β:=tr.β i N
  (originalActionNumeratorP (n:=n) β).re/(zA n β).re -
    ratio n β*((originalActionNumeratorA (n:=n) β).re/(zA n β).re)

theorem originalRelativeActionEnergy (tr:Trajectory)(i N:ℕ):
    energy tr i N =
      (3/(4*Real.pi^2)) * originalRelativeAction tr i N /
        (ratio (tr.size i N) (tr.β i N) * tr.side i^4):=by
  have h:=real_positive (tr.lattice i N) (tr.β i N)
  rw [originalEnergyRelativeAction]
  unfold originalRelativeAction ratio
  rw [←zP_real,←zA_real]
  field_simp [h.1.ne',h.2.ne',Real.pi_ne_zero,(tr.side_pos i).ne']
  <;> ring

open Filter Topology
/-- Exact original EnergyNonneg finite-to-fixed-period trace rebind.
The only nontrivial limit hypothesis here is the ACTUAL relative
old action-mark trace from Vacuum Lemma4 / Prop1, before dividing
by the P vacuum. The same strict arbitrary cutoff witness has
positive r supplied by LimitsAt. a and m are those actual old
flux/calibration numbers. No EnergyZero or separate normalization. -/
theorem originalEnergyLimitOfRelativeTrace
    (tr:Trajectory)(i:ℕ)(c:ℕ→ℕ)(r a m:ℝ)(hr:0<r)(ha:0<a)
    (hR:Tendsto (fun j=>ratio (tr.size i (c j)) (tr.β i (c j))) atTop (𝓝 r))
    (hTrace:Tendsto (fun j=>originalRelativeAction tr i (c j)) atTop
      (𝓝 ((4*Real.pi^2/3)*r*tr.side i^4*(-m/a)))):
    Tendsto (fun j=>energy tr i (c j)) atTop (𝓝 (-m/a)):=by
  have hd: r*tr.side i^4≠0:=mul_ne_zero hr.ne' (pow_ne_zero _ (tr.side_pos i).ne')
  have h:=((tendsto_const_nhds (x:=3/(4*Real.pi^2))).mul hTrace).div
    (hR.mul tendsto_const_nhds) hd
  simp_rw [←originalRelativeActionEnergy] at h
  convert h using 1
  field_simp [hr.ne',(tr.side_pos i).ne',Real.pi_ne_zero,ha.ne']
  <;> ring

end PhysicalSector
#print axioms PhysicalSector.originalEnergyRelativeAction
