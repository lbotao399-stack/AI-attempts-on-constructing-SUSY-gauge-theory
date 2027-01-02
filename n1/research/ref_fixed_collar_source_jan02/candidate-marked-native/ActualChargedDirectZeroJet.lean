import ActualSameTagMassRead
/-! Exact charged projected zero first jet by differentiation of actual
two-sided projector identity, rather than a Kato frame. Candidate. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Tap.Charged
open Function Filter Matrix Lattice Fir Tap Scroll Fock
open scoped Topology Matrix Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
variable {n:Type*}[Fintype n][DecidableEq n]
lemma direct_zero_jet (A L R:ℝ→Op n)(D DL DR:Op n)(Gamma:Op n)
    (e:ℂ)(he:e*e=1)
    (ha:HasDerivAt A D 0)(hl:HasDerivAt L DL 0)(hr:HasDerivAt R DR 0)
    (hproj:∀ᶠ t in 𝓝 (0:ℝ),A t=L t*A t*R t)
    (hzero:A 0=0)
    (hinv:∀ᶠ t in 𝓝 (0:ℝ),A (-t)=Gamma*A t*Gammaᵀ)
    (hL:Gamma*L 0=e•L 0)(hR:R 0*Gammaᵀ=e•R 0):D=0:=by
  have hd: D=L 0*D*R 0:=by
    have hg:=((hl.mul ha).mul hr).congr_of_eventuallyEq hproj
    have h:=ha.unique hg
    simpa [hzero] using h
  have hpar:(-D)=Gamma*D*Gammaᵀ:=by
    have hneg:HasDerivAt (fun t:ℝ=>A (-t)) (-D) 0:=by
      convert ha.comp 0 (hasDerivAt_neg (0:ℝ)) using 1 <;> simp
    have hpos:HasDerivAt (fun t:ℝ=>Gamma*A t*Gammaᵀ) (Gamma*D*Gammaᵀ) 0:=
      (ha.const_mul Gamma).mul_const Gammaᵀ
    exact hneg.unique (hpos.congr_of_eventuallyEq hinv)
  have hg:Gamma*D*Gammaᵀ=D:=by
    calc
      _ = (Gamma*L 0)*D*(R 0*Gammaᵀ):=by nth_rw 1 [hd];simp [Matrix.mul_assoc]
      _ = _:=by rw [hL,hR,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,
          smul_smul,he,one_smul,←hd]
  rw [hg] at hpar
  exact neg_eq_self.mp hpar

def inversion4:Signed:=⟨Equiv.refl _,fun _=>true⟩
def gammaUnit:UNI SpinIdx:=⟨grading,by
  constructor <;> rw [gradingAdj.star_eq,gradingOne]⟩
lemma inversionJet:JetS inversion4 false false gammaUnit:=by
  refine ⟨fun i=>?_,?_,spinJ_grading⟩
  · apply Mir.twist_comm
    exact gradingSwap i
  · apply Mir.twist_comm
    rfl
end YM.CF.Tap.Charged
