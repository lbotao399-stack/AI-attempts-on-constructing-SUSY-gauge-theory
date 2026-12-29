import XuGap.ActualOriginalWindowGaugeFullStep
namespace XuGap
noncomputable section
open Matrix
open scoped Matrix BigOperators
variable {b s:Type} [Fintype b] [Fintype s] [DecidableEq s]
/-- Original gauge (1) completed fine Hessian is positive on the
same nonzero folded cut. No new spectral positivity assumption:
original full physical H has gradient-only kernel and actual site
Laplacian has an inverse on the cut. -/
theorem actualWindowGaugeCompletedPositive
    (H:Matrix b b ℝ) (df:Matrix b s ℝ) (Li:Matrix s s ℝ)
    (hLi:Li*(df.transpose*df)=1) (hH:H.PosSemidef)
    (hker:∀u:b→ℝ,originalRealQuadratic944 H u=0→∃ φ:s→ℝ,u=df.mulVec φ):
    (H+df*df.transpose).PosDef:=by
  have hs:H.transpose=H:=by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.1
  constructor
  · change (H+df*df.transpose)ᴴ=_
    rw [Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.transpose_add,Matrix.transpose_mul,Matrix.transpose_transpose,hs]
  · intro u hu
    have he:originalRealQuadratic944 (H+df*df.transpose) u=
      originalRealQuadratic944 H u+(df.transpose.mulVec u)⬝ᵥ(df.transpose.mulVec u):=by
      have hh:=actualWindowGaugeCurvatureQuadratic (1:Matrix s s ℝ) df.transpose u
      simp only [Matrix.transpose_transpose,Matrix.mul_one,originalRealQuadratic944,star_trivial,Matrix.one_mulVec] at hh
      simp only [originalRealQuadratic944,Matrix.add_mulVec,dotProduct_add,star_trivial,hh]
    change 0<originalRealQuadratic944 (H+df*df.transpose) u
    rw [he]
    have h0:0≤originalRealQuadratic944 H u:=hH.2 _
    let v:=df.transpose.mulVec u
    have hv:0≤v⬝ᵥv:=Finset.sum_nonneg (fun i _=>mul_self_nonneg (v i))
    change 0<originalRealQuadratic944 H u+v⬝ᵥv
    by_contra! hz
    have hq:originalRealQuadratic944 H u=0:=by linarith
    have hv0:v⬝ᵥv=0:=by linarith
    have hve:v=0:=dotProduct_self_eq_zero.mp hv0
    obtain ⟨φ,hφ⟩:=hker u hq
    change df.transpose.mulVec u=0 at hve
    rw [hφ,Matrix.mulVec_mulVec] at hve
    have hp:=congrArg Li.mulVec hve
    rw [Matrix.mulVec_mulVec,hLi,Matrix.one_mulVec,Matrix.mulVec_zero] at hp
    exact hu (by rw [hφ,hp,Matrix.mulVec_zero])
#print axioms actualWindowGaugeCompletedPositive
end
end XuGap
