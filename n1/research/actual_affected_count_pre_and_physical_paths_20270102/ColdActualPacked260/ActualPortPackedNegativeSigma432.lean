import ActualPortPackedFourierX432
/-! Literal negative-J packed mark representing the positive PRE
Fourier column after the single common i phase. Coefficients are
fixed by J, not fitted or adjusted per word. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
set_option maxHeartbeats 650000
variable {n:Type*}[Fintype n][LinearOrder n]
def actualPortPackedNegativeSigma432(s:Finset n)(J:Op n)(i:n):FC n:=
    (-Complex.I) • ∑j,J i j • actualPortPackedX432 s (-J) j

theorem actualPortPackedNegativeSigma432_eq(s:Finset n)(J:Op n)(hJ:J*J= -1)
    (hCross:∀i j,¬(i∈s↔j∈s)→J i j=0)(i:n):
    twist (quantU (actualPortPackedPhase432 (n:=n)))
      (actualPortPackedNegativeSigma432 s J i)=
      actualPortNativeFourierOp432 s (J*cutM s) i:=by
  rw [actualPortPackedFourierX432 s J hJ hCross]
  unfold actualPortPackedNegativeSigma432
  simp only [twist_scalar,map_sum,actualPortPackedPhaseX432,Finset.smul_sum,Finset.sum_neg_distrib]
  rw [←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have h:((-Complex.I)*J i j)*(-Complex.I)= -J i j:=by
    calc
      _=J i j*((-Complex.I)*(-Complex.I)):=by ring
      _= -J i j:=by rw [neg_mul_neg,Complex.I_mul_I];ring
  rw [smul_smul,smul_smul,h,neg_smul]

theorem actualPortPackedNegativeSigmaWord432(s:Finset n)(J:Op n)(hJ:J*J= -1)
    (hCross:∀i j,¬(i∈s↔j∈s)→J i j=0)(L:List n):
    twist (quantU (actualPortPackedPhase432 (n:=n)))
      ((L.map (actualPortPackedNegativeSigma432 s J)).prod)=
      (L.map (actualPortNativeFourierOp432 s (J*cutM s))).prod:=by
  induction L with
  | nil=>simp
  | cons i L ih=>simp [actualPortPackedNegativeSigma432_eq s J hJ hCross,ih]
end
end Paper
#print axioms Paper.actualPortPackedNegativeSigma432_eq
#print axioms Paper.actualPortPackedNegativeSigmaWord432
