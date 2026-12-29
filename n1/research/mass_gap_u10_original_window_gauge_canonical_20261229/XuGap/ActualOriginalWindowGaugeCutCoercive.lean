import XuGap.ActualOriginalWindowGaugeExactPair
namespace XuGap
noncomputable section
open Matrix
open scoped Matrix BigOperators
variable {a n r:Type} [Fintype a] [Fintype n] [Fintype r] [DecidableEq n] [DecidableEq r]
/-- Original joint positive action on actual finite folded cut from
the exact physical Hessian nullspace (gradients only), rooted
predictor identity and invertible coarse cut Laplacian. Positivity
is a conclusion, not an extra independent covariance hypothesis. -/
theorem actualWindowGaugeCutCoercive
    (Kf:Matrix a a ℝ) (Qr:Matrix n a ℝ) (G:Matrix a r ℝ) (dc:Matrix n r ℝ)
    (Li:Matrix r r ℝ) (hLi:Li*(dc.transpose*dc)=1)
    (hKf:Kf.PosSemidef)
    (hker:∀ u:a→ℝ,originalRealQuadratic944 Kf u=0→∃ f:r→ℝ,u=G.mulVec f)
    (hG:Qr*G=dc) (α:ℝ) (hα:0<α):
    let A:=Kf+α • (Qr.transpose*Qr)
    let X:=α • Qr.transpose
    let D:=α • (1:Matrix n n ℝ)+dc*dc.transpose
    (Matrix.fromBlocks A (-X) (-X.transpose) D).PosDef:=by
  let A:=Kf+α • (Qr.transpose*Qr)
  let X:=α • Qr.transpose
  let D:=α • (1:Matrix n n ℝ)+dc*dc.transpose
  let Q:=Matrix.fromBlocks A (-X) (-X.transpose) D
  change Q.PosDef
  constructor
  · change Qᴴ=Q
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    have hKf':Kf.transpose=Kf:=by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hKf.1
    simp [Q,A,X,D,Matrix.fromBlocks_transpose,Matrix.transpose_add,Matrix.transpose_mul,Matrix.transpose_smul,hKf']
  · intro x hx
    let u:=x∘Sum.inl
    let B:=x∘Sum.inr
    have hx':x=Sum.elim u B:=by funext i; cases i <;> rfl
    change 0<originalRealQuadratic944 Q x
    rw [hx']
    have he:=actualWindowGaugeOriginalAction Kf Qr dc α u B
    change originalRealQuadratic944 Q (Sum.elim u B)=_ at he
    rw [he]
    have h0:0≤originalRealQuadratic944 Kf u:=hKf.2 u
    let v:=B-Qr.mulVec u
    let w:=dc.transpose.mulVec B
    have hv:0≤v ⬝ᵥ v:=Finset.sum_nonneg (fun i _=>mul_self_nonneg (v i))
    have hw:0≤w ⬝ᵥ w:=Finset.sum_nonneg (fun i _=>mul_self_nonneg (w i))
    change 0<originalRealQuadratic944 Kf u+α*(v ⬝ᵥ v)+w ⬝ᵥ w
    by_contra! hh
    have hv0:v ⬝ᵥ v=0:=by nlinarith
    have hw0:w ⬝ᵥ w=0:=by nlinarith
    have hq:originalRealQuadratic944 Kf u=0:=by nlinarith
    have hve:v=0:=dotProduct_self_eq_zero.mp hv0
    have hwe:w=0:=dotProduct_self_eq_zero.mp hw0
    obtain ⟨f,hf⟩:=hker u hq
    have hB:B=dc.mulVec f:=by
      dsimp [v] at hve
      rw [hf,Matrix.mulVec_mulVec,hG] at hve
      exact sub_eq_zero.mp hve
    have hdc:dc.transpose.mulVec (dc.mulVec f)=0:=by
      change dc.transpose.mulVec B=0 at hwe
      rwa [hB] at hwe
    have hff:=congrArg Li.mulVec hdc
    simp only [Matrix.mulVec_mulVec,←Matrix.mul_assoc,hLi,Matrix.one_mulVec,Matrix.mulVec_zero] at hff
    have hu:u=0:=by rw [hf,hff,Matrix.mulVec_zero]
    have hB0:B=0:=by rw [hB,hff,Matrix.mulVec_zero]
    apply hx
    rw [hx',hu,hB0]
    funext k; cases k <;> rfl
#print axioms actualWindowGaugeCutCoercive
end
end XuGap
