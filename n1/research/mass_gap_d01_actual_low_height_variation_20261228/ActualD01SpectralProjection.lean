import XuGap.ActualD01NativeInverse
import XuGap.ActualU1MatrixSpectralU01
set_option linter.unusedSectionVars false
namespace XuGap.ActualD01SpectralProjection
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexOrder
open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualD01NativeInverse ActualU1PolaritySpectralU01
variable {n:ℕ} [NeZero n]
theorem energy_positive (U:Config n):(inverseEnergy U).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self (overlap U)
def energyFrame (U:Config n):Op n := (energy_positive U).1.eigenvectorUnitary.val
def energyEigen (U:Config n):Slot n→ℝ := (energy_positive U).1.eigenvalues
theorem energyFrame_unitary_left (U:Config n):star (energyFrame U)*energyFrame U=1 :=
  (energy_positive U).1.eigenvectorUnitary.property.1
theorem energyFrame_unitary_right (U:Config n):energyFrame U*star (energyFrame U)=1 :=
  (energy_positive U).1.eigenvectorUnitary.property.2
theorem energy_spectral (U:Config n):inverseEnergy U=spec (energyFrame U) (energyEigen U) := by
  exact (energy_positive U).1.spectral_theorem
theorem energy_eigen_nonnegative (U:Config n) (i:Slot n):0≤energyEigen U i :=
  (energy_positive U).eigenvalues_nonneg i
theorem energy_chir_commutes (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0):
    Commute (inverseEnergy U) chir := by
  change (star (overlap U)*overlap U)*chir=chir*(star (overlap U)*overlap U)
  have hc:=actual_overlap_star β U h
  have hr:=actual_overlap_normal β U h
  calc
    _=star (overlap U)*(overlap U*chir):=by noncomm_ring
    _=star (overlap U)*(chir*star (overlap U)):=by
      have hswap:overlap U*chir=chir*star (overlap U):=by
        conv_rhs => rw [hc]
        rw [show chir*(chir*overlap U*chir)=(chir*chir)*overlap U*chir by noncomm_ring,actual_chir_sq,one_mul]
      rw [hswap]
    _=(star (overlap U)*chir)*star (overlap U):=by noncomm_ring
    _=(chir*overlap U)*star (overlap U):=by
      have hswap:star (overlap U)*chir=chir*overlap U:=by
        conv_lhs => rw [hc]
        rw [mul_assoc (chir*overlap U) chir chir,actual_chir_sq,mul_one]
      rw [hswap]
    _=chir*(overlap U*star (overlap U)):=by noncomm_ring
    _=_:=by rw [←hr]
theorem energy_inverse_commutes (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0)
    (hu:IsUnit (overlap U)):Commute (inverseEnergy U) (centeredInverse U) := by
  obtain ⟨hl,hr⟩:=inverse_two_sided _ hu
  have hn:=actual_overlap_normal β U h
  let H:=inverseEnergy U
  let D:=overlap U
  let T:=D⁻¹
  have hc:Commute H D := by
    change (star D*D)*D=D*(star D*D)
    rw [←mul_assoc D (star D) D,←hn]
  have ht:Commute H T:=by
    change H*T=T*H
    calc
      _=T*(D*H)*T:=by rw [←mul_assoc,hl,one_mul]
      _=T*(H*D)*T:=by rw [←hc.eq]
      _=_:=by
        calc
          _=T*H*(D*T):=by noncomm_ring
          _=_:=by rw [hr,mul_one]
  change Commute H (T-1)
  exact ht.sub_right (Commute.one_right H)
def energyMask (U:Config n) (keep:ℝ→Bool):Op n:=
  spec (energyFrame U) (fun i=>if keep (energyEigen U i) then 1 else 0)
def heightProjection (U:Config n) (c:ℝ):Op n:=
  energyMask U (fun x=>decide (x=c^2))
def lowProjection (U:Config n) (q:ℝ):Op n:=
  energyMask U (fun x=>decide (0<x ∧ x≤q^2))
theorem energyMask_idempotent (U:Config n) (keep:ℝ→Bool):
    energyMask U keep*energyMask U keep=energyMask U keep := by
  unfold energyMask
  rw [spec_mul _ (energyFrame_unitary_left U)]
  apply congrArg (spec (energyFrame U))
  funext i
  by_cases h:keep (energyEigen U i)=true <;> simp [h]
theorem energyMask_selfadjoint (U:Config n) (keep:ℝ→Bool):
    star (energyMask U keep)=energyMask U keep := by
  unfold energyMask spec
  have hdiag:star (Matrix.diagonal (fun i:Slot n=>((if keep (energyEigen U i) then 1 else 0:ℝ):ℂ))) =
      Matrix.diagonal (fun i:Slot n=>((if keep (energyEigen U i) then 1 else 0:ℝ):ℂ)) := by
    ext i j
    by_cases hij:i=j
    · subst j; simp [Matrix.star_eq_conjTranspose]
    · simp [Matrix.star_eq_conjTranspose,hij,Ne.symm hij]
  rw [star_mul,star_mul,star_star,hdiag,mul_assoc]
theorem energyMask_commutes (U:Config n) (keep:ℝ→Bool) (M:Op n)
    (h:Commute (inverseEnergy U) M):Commute (energyMask U keep) M := by
  let V:=energyFrame U
  let B:=star V*M*V
  let A:=Matrix.diagonal fun i:Slot n=>(energyEigen U i:ℂ)
  let E:=Matrix.diagonal fun i:Slot n=>((if keep (energyEigen U i) then 1 else 0:ℝ):ℂ)
  have hVL:star V*V=1:=energyFrame_unitary_left U
  have hVR:V*star V=1:=energyFrame_unitary_right U
  have hH:inverseEnergy U=V*A*star V:=energy_spectral U
  have hM:M=V*B*star V:=by
    dsimp [B]
    rw [←mul_assoc V (star V*M) V,←mul_assoc V (star V) M,hVR,one_mul,mul_assoc,hVR,mul_one]
  have hh:=congrArg (fun X:Op n=>star V*X*V) h.eq
  have hAB:A*B=B*A := by
    calc
      _=star V*(inverseEnergy U*M)*V:=by
        rw [hH]; dsimp [B]
        rw [show star V*(V*A*star V*M)*V=(star V*V)*A*(star V*M*V) by noncomm_ring,hVL,one_mul]
      _=star V*(M*inverseEnergy U)*V:=hh
      _=_:=by rw [hH]; dsimp [B]; rw [show star V*(M*(V*A*star V))*V=(star V*M*V)*A*(star V*V) by noncomm_ring,hVL,mul_one]
  have hEB:E*B=B*E := by
    ext i j
    have hv:=congrArg (fun X:Op n=>X i j) hAB
    simp only [A,Matrix.diagonal_mul,Matrix.mul_diagonal] at hv
    have he:((energyEigen U i:ℂ)-(energyEigen U j:ℂ))*B i j=0:=by linear_combination hv
    rcases mul_eq_zero.mp he with he|he
    · have hreal:energyEigen U i=energyEigen U j:=by exact_mod_cast sub_eq_zero.mp he
      simp [E,Matrix.diagonal_mul,Matrix.mul_diagonal,hreal,mul_comm]
    · simp [E,Matrix.diagonal_mul,Matrix.mul_diagonal,he]
  change (V*E*star V)*M=M*(V*E*star V)
  rw [hM]
  calc
    _=V*E*(star V*V)*B*star V:=by noncomm_ring
    _=V*(E*B)*star V:=by rw [hVL,mul_one,mul_assoc V E B]
    _=V*(B*E)*star V:=by rw [hEB]
    _=V*B*(star V*V)*E*star V:=by rw [hVL]; noncomm_ring
    _=_:=by noncomm_ring
theorem height_energy (U:Config n) (c:ℝ):
    inverseEnergy U*heightProjection U c=((c^2:ℝ):ℂ) • heightProjection U c := by
  unfold heightProjection energyMask
  rw [energy_spectral U,spec_mul _ (energyFrame_unitary_left U),←spec_smul]
  apply congrArg (spec (energyFrame U))
  funext i
  by_cases h: energyEigen U i=c^2 <;> simp [h]
#print axioms energy_positive
#print axioms energyFrame_unitary_left
#print axioms energyFrame_unitary_right
#print axioms energy_spectral
#print axioms energy_eigen_nonnegative
#print axioms energy_chir_commutes
#print axioms energy_inverse_commutes
#print axioms energyMask_idempotent
#print axioms energyMask_selfadjoint
#print axioms energyMask_commutes
#print axioms height_energy
end
end XuGap.ActualD01SpectralProjection
