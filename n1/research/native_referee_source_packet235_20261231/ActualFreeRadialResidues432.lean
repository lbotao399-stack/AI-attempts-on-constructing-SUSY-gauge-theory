import ActualFreeSSOneLetter432

/-! Finite angular residue algebra of original PhysicalCharges
Lemma 1. Surface measure constants arise from the unit S³ area
2π² and second moment (π²/2) δ. The analytic radial/Taylor
supplier is separate; this file has no coincident kernel. -/
namespace ChargeCalibration
open LinearJets.RadialGaussian XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix
noncomputable section

def commD (A B : Dirac) : Dirac := A*B-B*A

theorem slash_comm_normal (n : Four) (hn : ∑ j,(n j)^2=1) (b : Fin 4) :
    commD (slash n) (gammaSpin b)*slash n =
      (2*n b) • slash n-2•gammaSpin b := by
  have h := commute_slash n b
  have h2 := congrArg (fun M:Dirac=>M*slash n) h
  simp only [add_mul,smul_mul_assoc,one_mul,mul_assoc,slash_sq hn,mul_one] at h2
  unfold commD
  rw [sub_mul,mul_assoc,slash_sq hn,mul_one]
  module [h2]

/-- Curvature gamma matrix against radial normal, after the
actual Hessian reduction. This expression is what is integrated
for the one-letter F flux. -/
def radialFmatrix (n : Four) (a b : Fin 4) : Dirac :=
  (2:ℂ) • commD (gammaSpin a) (gammaSpin b)*slash n -
   (4:ℂ) • ((n a) • commD (slash n) (gammaSpin b) -
            (n b) • commD (slash n) (gammaSpin a))*slash n

theorem radialFmatrix_reduced (n : Four) (hn : ∑ j,(n j)^2=1) (a b : Fin 4) :
    radialFmatrix n a b =
      (2:ℂ) • (commD (gammaSpin a) (gammaSpin b)*slash n)+
      (8:ℂ) • ((n a) • gammaSpin b-(n b) • gammaSpin a) := by
  unfold radialFmatrix
  simp only [smul_mul_assoc,sub_mul,slash_comm_normal n hn,smul_sub,smul_smul,sub_sub]
  match_scalars <;> ring

/-- Exact angular linear Taylor contribution after second-moment
integration on S³. The two terms are the Dirac and derivative
parts respectively, with no angular fourth-moment leftover. -/
def radialFTaylor (a b : Fin 4) (dX : Fin 4→Dirac) : Dirac :=
  -((Real.pi:ℂ)^2*κ/2) •
    ((2:ℂ) • (commD (gammaSpin a) (gammaSpin b)*
      (∑ ν:Fin 4,gammaSpin ν*dX ν))+
     (8:ℂ) • (gammaSpin b*dX a-gammaSpin a*dX b))

theorem radialFTaylor_normalized (a b : Fin 4) (dX : Fin 4→Dirac)
    (hX : ∑ ν:Fin 4,gammaSpin ν*dX ν=0) :
    radialFTaylor a b dX=(-4:ℂ) • (gammaSpin b*dX a-gammaSpin a*dX b) := by
  have h : (Real.pi:ℂ)^2*κ=1 := by
    unfold κ
    rw [zpow_neg _ (2:ℤ)]
    norm_num
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  unfold radialFTaylor
  rw [hX,mul_zero,smul_zero,zero_add,h,smul_smul]
  norm_num

/-- Exact normalized one-letter X residue: slash(n)^2=1 and
the surface area contributes c1=2 for κ=1/π². -/
def radialXResidue (q β : Fin 4) (p : Fin 6) : ℂ :=
  (2*(Real.pi:ℂ)^2*κ) *
    (gammaSpin (planeFirst p)*gammaSpin (planeSecond p)*(-chargeSpin)) q β

theorem radialX_eq_qX (q β : Fin 4) (p : Fin 6) :
    radialXResidue q β p=qX q β p := by
  have h : (Real.pi:ℂ)^2*κ=1 := by
    unfold κ
    rw [zpow_neg _ (2:ℤ)]
    norm_num
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  unfold radialXResidue qX
  rw [mul_assoc,h,mul_one]
  fin_cases q <;> fin_cases β <;> fin_cases p <;>
    norm_num [planeFirst,planeSecond,gammaSpin,chargeSpin_literal,Matrix.mul_apply,
      Fin.sum_univ_succ,Complex.I_sq]

/-- The normalized F residue is literally the qF coefficients
on each derivative spinor column. -/
theorem radialF_eq_qF (p : Fin 6) (dX : Fin 4→Dirac)
    (hX : ∑ ν:Fin 4,gammaSpin ν*dX ν=0) (q b : Fin 4) :
    radialFTaylor (planeFirst p) (planeSecond p) dX q b =
      ∑ μ:Fin 4,∑ a:Fin 4,qF q p μ a*dX μ a b := by
  rw [radialFTaylor_normalized _ _ _ hX]
  simp [qF,Matrix.smul_apply,Matrix.sub_apply,Matrix.mul_apply,Finset.sum_sub_distrib,
    Finset.mul_sum,Finset.sum_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  ring

end
end ChargeCalibration

#print axioms ChargeCalibration.slash_comm_normal
#print axioms ChargeCalibration.radialX_eq_qX
#print axioms ChargeCalibration.radialF_eq_qF
