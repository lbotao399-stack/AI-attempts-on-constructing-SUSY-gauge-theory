import OriginalActualPhysicalChiralGramSplit432
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace ActualU08RosterHeightCap432
open scoped BigOperators Matrix ComplexOrder
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 OriginalActualPairedGram432
noncomputable section
variable {n:ℕ}[NeZero n] {r:ℕ}

/-- The original (1-D) M_m^{-1} insertion before its physical charge
matrix. At positive mass it exists on the actual admitted overlap. -/
def actualEffectiveK (U:Config n)(m:ℝ):Op n:=(1-overlap U)*(massive U m)⁻¹

/-- Original overlap Ginsparg–Wilson Hermitian part, before multiplying
by the one vacuum. There is no positivity test or inversion on a selected
Gram. The exact finite D†+D=2D†D and M invertibility are original admitted
spectral inputs. -/
theorem actualEffectiveKHermitianPart (U:Config n)(m:ℝ)
    (hGW:(overlap U)ᴴ+overlap U=(2:ℂ) • ((overlap U)ᴴ*overlap U))
    (hM:IsUnit (massive U m).det):
    actualEffectiveK U m+(actualEffectiveK U m)ᴴ=
      ((2*m:ℝ):ℂ) • ((actualEffectiveK U m)ᴴ*actualEffectiveK U m):=by
  let D:Op n:=overlap U
  let A:Op n:=1-D
  let M:Op n:=massive U m
  let K:Op n:=A*M⁻¹
  have hm:M=D+(m:ℂ) • A:=by
    unfold M D A massive
    push_cast
    module
  have hA:Aᴴ=1-Dᴴ:=by simp [A]
  have hzero:Dᴴ*A+Aᴴ*D=0:=by
    rw [hA]
    unfold A
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one]
    change Dᴴ+D=(2:ℂ) • (Dᴴ*D) at hGW
    calc
      _=Dᴴ+D-(2:ℂ) • (Dᴴ*D):=by module
      _=0:=by rw [hGW,sub_self]
  have hHerm:Mᴴ*A+Aᴴ*M=((2*m:ℝ):ℂ) • (Aᴴ*A):=by
    rw [hm,Matrix.conjTranspose_add,Matrix.conjTranspose_smul]
    have hms:star (m:ℂ)=(m:ℂ):=by simp
    simp only [hms,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul]
    have hhd:(Dᴴ*A+(m:ℂ) • (Aᴴ*A))+(Aᴴ*D+(m:ℂ) • (Aᴴ*A))=
        (Dᴴ*A+Aᴴ*D)+((2*m:ℝ):ℂ) • (Aᴴ*A):=by
      push_cast
      module
    rw [hhd,hzero,zero_add]
  have hMright:M*M⁻¹=1:=Matrix.mul_nonsing_inv M hM
  have hMleft:M⁻¹*M=1:=Matrix.nonsing_inv_mul M hM
  have hAdj:(M⁻¹)ᴴ*Mᴴ=1:=by rw [←Matrix.conjTranspose_mul,hMright,Matrix.conjTranspose_one]
  change K+Kᴴ=((2*m:ℝ):ℂ) • (Kᴴ*K)
  unfold K
  rw [Matrix.conjTranspose_mul]
  calc
    _=(M⁻¹)ᴴ*(Mᴴ*A+Aᴴ*M)*M⁻¹:=by
      rw [Matrix.mul_add,Matrix.add_mul]
      congr 1
      · rw [←Matrix.mul_assoc,hAdj,Matrix.one_mul]
      · rw [←Matrix.mul_assoc (M⁻¹)ᴴ Aᴴ M,Matrix.mul_assoc ((M⁻¹)ᴴ*Aᴴ),hMright,Matrix.mul_one]
    _=_:=by
      rw [hHerm,Matrix.mul_smul,Matrix.smul_mul]
      congr 1
      simp only [Matrix.mul_assoc]

/-- Same physical Weyl paired rows see exactly m |K|². The inputs are
the original chirality identities and actual marked raw rows: no other
normalizing Pfaffian can be inserted. -/
theorem actualEffectiveSameChirality (U:Config n)(m:ℝ)
    (F:Matrix (Fin r) (Slot n) ℂ)(s:ℂ)
    (hs:star s=s)(hs2:s*s=1)
    (hF:physicalPartnerRows F*(chir:Op n)=s • physicalPartnerRows F)
    (hchir:(chir:Op n)ᴴ=chir)
    (hKchir:(chir:Op n)*actualEffectiveK U m*chir=(actualEffectiveK U m)ᴴ)
    (hGW:(overlap U)ᴴ+overlap U=(2:ℂ) • ((overlap U)ᴴ*overlap U))
    (hM:IsUnit (massive U m).det):
    physicalPartnerRows F*actualEffectiveK U m*(physicalPartnerRows F)ᴴ=
      (m:ℂ) • (physicalPartnerRows F*((actualEffectiveK U m)ᴴ*actualEffectiveK U m)*(physicalPartnerRows F)ᴴ):=by
  let W:=physicalPartnerRows F
  let K:=actualEffectiveK U m
  have hF':W*(chir:Op n)=s • W:=hF
  have hFstar:(chir:Op n)*Wᴴ=s • Wᴴ:=by
    calc
      _=(W*(chir:Op n))ᴴ:=by rw [Matrix.conjTranspose_mul,hchir]
      _=(s • W)ᴴ:=congrArg (fun X:Matrix (PIndex r) (Slot n) ℂ=>Xᴴ) hF'
      _=_:=by rw [Matrix.conjTranspose_smul,hs]
  have hsame:W*Kᴴ*Wᴴ=W*K*Wᴴ:=by
    change (chir:Op n)*K*chir=Kᴴ at hKchir
    rw [←hKchir]
    calc
      _=(W*(chir:Op n))*K*((chir:Op n)*Wᴴ):=by simp only [Matrix.mul_assoc]
      _=(s • W)*K*(s • Wᴴ):=by rw [hF',hFstar]
      _=W*K*Wᴴ:=by rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,hs2,one_smul]
  have hh:=congrArg (fun A:Op n=>W*A*Wᴴ) (actualEffectiveKHermitianPart U m hGW hM)
  change W*(K+Kᴴ)*Wᴴ=W*(((2*m:ℝ):ℂ) • (Kᴴ*K))*Wᴴ at hh
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul] at hh
  rw [hsame] at hh
  push_cast at hh
  change W*K*Wᴴ=(m:ℂ) • (W*(Kᴴ*K)*Wᴴ)
  have ht: (2:ℂ) • (W*K*Wᴴ-(m:ℂ) • (W*(Kᴴ*K)*Wᴴ))=0:=by
    calc
      _=W*K*Wᴴ+W*K*Wᴴ-((2:ℂ)*(m:ℂ)) • (W*(Kᴴ*K)*Wᴴ):=by module
      _=0:=sub_eq_zero.mpr hh
  exact sub_eq_zero.mp ((smul_eq_zero.mp ht).resolve_left (by norm_num))

end
end ActualU08RosterHeightCap432
#print axioms ActualU08RosterHeightCap432.actualEffectiveKHermitianPart
#print axioms ActualU08RosterHeightCap432.actualEffectiveSameChirality
