import Paper.Wilson
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic

/-! Literal new regulator choice for the actual doubled Paper.Target
(the existential IsCutoff, not the old one-grid radius). Global
smooth flat glue; only its protected interior is analytic.
Source-level candidate, no replay asserted. -/
namespace Paper
open Matrix Complex
open scoped Matrix.Norms.L2Operator
noncomputable section
attribute [local instance] YM.CF.opCStarAlgebra

def doubledTargetTraceBump (t:ℝ):ℝ :=
  expNegInvGlue (1-(2000:ℝ)^2*(2-t))

def doubledTargetCutoff (g:SU2):ℝ :=
  doubledTargetTraceBump (trace g.val).re

/-- Exact operator chord square for the target SU(2) type.
Not an unproved normalization comparison with an old gauge group. -/
theorem doubledTargetChordSquare (g:SU2):
    ‖g.val-1‖^2=2-(trace g.val).re:=by
  let A:Matrix (Fin 2) (Fin 2) ℂ:=g.val
  let B:Matrix (Fin 2) (Fin 2) ℂ:=!![A 1 1,-A 0 1;-A 1 0,A 0 0]
  have hU:A∈unitary (Matrix (Fin 2) (Fin 2) ℂ):=unitary_su g
  have hL:star A*A=1:=Unitary.star_mul_self_of_mem hU
  have hR:A*star A=1:=Unitary.mul_star_self_of_mem hU
  have hdet:A 0 0*A 1 1-A 0 1*A 1 0=1:=by
    simpa [A,Matrix.det_fin_two] using (mem_specialUnitaryGroup_iff.mp g.property).2
  have hBA:B*A=1:=by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply] <;>
      first | ring | linear_combination hdet
  have hB:B=star A:=by
    calc
      B=B*(A*star A):=by rw [hR,mul_one]
      _=(B*A)*star A:=by rw [mul_assoc]
      _=star A:=by rw [hBA,one_mul]
  have hd:A 1 1=star (A 0 0):=by
    exact congrArg (fun X:Matrix (Fin 2) (Fin 2) ℂ=>X 0 0) hB
  have ht:trace A=((2*(A 0 0).re:ℝ):ℂ):=by
    rw [Matrix.trace,Fin.sum_univ_two,hd]
    apply Complex.ext <;> simp [Complex.add_re,Complex.add_im,
      Complex.conj_re,Complex.conj_im] <;> ring
  have hu:=congrArg (fun X:Matrix (Fin 2) (Fin 2) ℂ=>(X 0 0).re) hR
  simp [Matrix.star_apply,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,
    Complex.add_re,Complex.mul_re,Complex.conj_re,Complex.conj_im] at hu
  have hs:0≤2-(trace A).re:=by
    rw [ht]
    simp
    nlinarith [sq_nonneg ((A 0 0).re-1),sq_nonneg ((A 0 0).im),
      sq_nonneg ((A 0 1).re),sq_nonneg ((A 0 1).im)]
  have hsum:star A+A=(((trace A).re:ℝ):ℂ) •
      (1:Matrix (Fin 2) (Fin 2) ℂ):=by
    rw [←hB,ht]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B,hd,Matrix.one_apply] <;>
      first | ring | (apply Complex.ext <;> simp [Complex.add_re,Complex.add_im,
        Complex.conj_re,Complex.conj_im] <;> ring)
  have hm:star (A-1)*(A-1)=((2-(trace A).re:ℝ):ℂ) •
      (1:Matrix (Fin 2) (Fin 2) ℂ):=by
    calc
      star (A-1)*(A-1)=star A*A-(star A+A)+1:=by
        simp only [star_sub,star_one]; noncomm_ring
      _=1-(((trace A).re:ℝ):ℂ) • (1:Matrix (Fin 2) (Fin 2) ℂ)+1:=by rw [hL,hsum]
      _=_:=by ext i j; simp [Matrix.one_apply]; split <;> simp <;> ring
  have hn:=CStarRing.norm_star_mul_self (x:=A-1)
  rw [hm,norm_smul,Complex.norm_real,abs_of_nonneg hs,norm_one,mul_one] at hn
  change ‖A-1‖^2=2-(trace A).re
  rw [pow_two,←hn]

theorem doubledTargetTraceBump_smooth:ContDiff ℝ ∞ doubledTargetTraceBump:=by
  unfold doubledTargetTraceBump
  exact expNegInvGlue.contDiff.comp (by fun_prop)

theorem doubledTargetCutoff_admitted:IsCutoff doubledTargetCutoff:=by
  refine ⟨⟨doubledTargetTraceBump,doubledTargetTraceBump_smooth,fun _=>rfl⟩,?_,?_,?_⟩
  · intro g
    exact expNegInvGlue.nonneg _
  · unfold doubledTargetCutoff doubledTargetTraceBump
    apply expNegInvGlue.pos_of_pos
    norm_num [Matrix.trace,Fin.sum_univ_two]
  · intro g hg
    have hp:0<1-(2000:ℝ)^2*(2-(trace g.val).re):=by
      by_contra! h
      exact hg (expNegInvGlue.zero_of_nonpos h)
    rw [←doubledTargetChordSquare g] at hp
    by_contra! h
    nlinarith [norm_nonneg (g.val-1)]

end
end Paper
#print axioms Paper.doubledTargetCutoff_admitted
