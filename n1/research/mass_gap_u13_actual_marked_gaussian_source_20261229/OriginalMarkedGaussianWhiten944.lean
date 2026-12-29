import XuGap.OriginalMarkedGaussianChange944
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Simultaneous exact real Gaussian whitening for original
comparison precision Q and actual symmetric tilt T. The SAME
change is used for both integrals. No independence of original
physical coordinates. Q positive definite and T symmetric are
the original physical covariance/tilt source inputs. -/
namespace XuGap
open Matrix
open scoped Matrix BigOperators
set_option maxHeartbeats 1500000
noncomputable section

variable {ι:Type} [Fintype ι] [DecidableEq ι]

theorem originalWhitenMatrix944 (Q:Matrix ι ι ℝ) (hq:Q.PosDef) :
    ∃ A:Matrix ι ι ℝ, star A * Q * A=1 := by
  classical
  let U:Matrix ι ι ℝ:=hq.1.eigenvectorUnitary
  let d:ι→ℝ:=fun i=>(Real.sqrt (hq.1.eigenvalues i))⁻¹
  let D:=Matrix.diagonal d
  refine ⟨U*D,?_⟩
  have hU:star U*Q*U=Matrix.diagonal hq.1.eigenvalues := by
    simpa [U, Function.comp_def] using hq.1.star_mul_self_mul_eq_diagonal
  have hD:star D=D:=by
    ext i j
    by_cases h:i=j
    · subst j; simp [D,Matrix.star_apply]
    · simp [D,Matrix.star_apply,Matrix.diagonal_apply,h,Ne.symm h]
  calc
    star (U*D)*Q*(U*D)=star D*(star U*Q*U)*D:=by rw [Matrix.star_mul]; noncomm_ring
    _=D*(Matrix.diagonal hq.1.eigenvalues)*D:=by rw [hD,hU]
    _=1:=by
      simp only [D,diagonal_mul_diagonal]
      ext i j
      by_cases h:i=j
      · subst j
        simp [d, hq.eigenvalues_pos i, Matrix.one_apply]
        have hp:0<Real.sqrt (hq.1.eigenvalues i):=Real.sqrt_pos.2 (hq.eigenvalues_pos i)
        have hs:=Real.sq_sqrt (hq.eigenvalues_pos i).le
        field_simp [hp.ne']
      · simp [Matrix.diagonal_apply,Matrix.one_apply,h]

/-- Whiten Q and then diagonalize the actual conjugated tilt,
using one M for both forms. -/
theorem originalWhitenTilt944 (Q T:Matrix ι ι ℝ) (hq:Q.PosDef) (ht:T.IsHermitian) :
    ∃ M:Matrix ι ι ℝ, ∃ u:ι→ℝ, M.det≠0 ∧ star M*Q*M=1 ∧ star M*T*M=Matrix.diagonal u := by
  obtain ⟨A,hA⟩:=originalWhitenMatrix944 Q hq
  let B:=star A*T*A
  have hB:B.IsHermitian:=by
    change star B=B
    have hts:star T=T:=ht
    dsimp [B]
    simp only [Matrix.star_mul,star_star,hts]
    noncomm_ring
  let V:Matrix ι ι ℝ:=hB.eigenvectorUnitary
  have hV:star V*V=1:=unitary.coe_star_mul_self hB.eigenvectorUnitary
  have hVD:star V*B*V=Matrix.diagonal hB.eigenvalues:=by
    simpa [V,Function.comp_def] using hB.star_mul_self_mul_eq_diagonal
  refine ⟨A*V,hB.eigenvalues,?_,?_,?_⟩
  · have hM:star (A*V)*Q*(A*V)=1:=by
      calc
        _=star V*(star A*Q*A)*V:=by rw [Matrix.star_mul]; noncomm_ring
        _=1:=by rw [hA,mul_one,hV]
    intro hz
    have e:=congrArg Matrix.det hM
    simp [Matrix.det_mul,hz] at e
  · calc
      _=star V*(star A*Q*A)*V:=by rw [Matrix.star_mul]; noncomm_ring
      _=1:=by rw [hA,mul_one,hV]
  · calc
      _=star V*B*V:=by rw [Matrix.star_mul]; dsimp [B]; noncomm_ring
      _=Matrix.diagonal hB.eigenvalues:=hVD

#print axioms originalWhitenMatrix944
#print axioms originalWhitenTilt944
end
end XuGap
