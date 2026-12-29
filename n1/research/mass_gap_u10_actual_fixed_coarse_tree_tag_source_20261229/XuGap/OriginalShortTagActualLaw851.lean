import XuGap.OriginalShortTagActualChart851
namespace XuGap.NativeSchwartz
noncomputable section
open Matrix MeasureTheory
open scoped Matrix BigOperators
variable {S R B i n o:Type} {rt:S→R}{root:R→S}{src dst:B→S}
 [Fintype B][Fintype i][Fintype n][Fintype o][DecidableEq i][DecidableEq B]
/- All full physical curl moments at a fixed same coarse field are
independent of the actual complete forest tag. The matrix change is
CONSTRUCTED from the exact original rooted path equivalence and the
two original complete coordinate charts. Only the actual Hessian,
rooted predictor and curl gradient laws enter. -/
omit [DecidableEq B] in
theorem originalShortTagActualLaw851
    (T U:OriginalShortTagForest851 S R B rt root src dst)
    (E:(i→ℝ)≃ₗ[ℝ]T.submodule)(F:(i→ℝ)≃ₗ[ℝ]U.submodule)
    (Kf:Matrix B B ℝ)(Qr:Matrix n B ℝ)(d1:Matrix o B ℝ)
    (hs:Kf.transpose=Kf)
    (hK:∀ φ:S→ℝ,Kf.mulVec (originalShortTagGradient851 (src:=src) (dst:=dst) φ)=0)
    (hQ:∀ φ:S→ℝ,(∀ r,φ (root r)=0)→Qr.mulVec (originalShortTagGradient851 (src:=src) (dst:=dst) φ)=0)
    (hD:∀ φ:S→ℝ,d1.mulVec (originalShortTagGradient851 (src:=src) (dst:=dst) φ)=0)
    (v:n→ℝ)(α:ℝ)(A:(o→ℝ)→ℝ)(hA:Measurable A):
    let J:=originalShortTagChartMatrix851 T E
    let J':=originalShortTagChartMatrix851 U F
    (∫ x:i→ℝ,A (d1.mulVec (J'.mulVec x))*originalShortTagWeight851 Kf Qr J' v α x)/
      (∫ x:i→ℝ,originalShortTagWeight851 Kf Qr J' v α x)=
    (∫ x:i→ℝ,A (d1.mulVec (J.mulVec x))*originalShortTagWeight851 Kf Qr J v α x)/
      (∫ x:i→ℝ,originalShortTagWeight851 Kf Qr J v α x):=by
  dsimp only
  let J:=originalShortTagChartMatrix851 T E
  let J':=originalShortTagChartMatrix851 U F
  let M:=LinearMap.toMatrix' (originalShortTagChartChange851 T U E F).toLinearMap
  let G:=J'*M-J
  have hM:M.det≠0:=originalShortTagChartChangeDet851 T U E F
  have hJ:J'*M=J+G*(1:Matrix i i ℝ):=by rw [Matrix.mul_one];dsimp [G];abel
  have hg(x:i→ℝ):G.mulVec x=
      originalShortTagGradient851 (src:=src) (dst:=dst) (originalShortTagPath851 U.path (E x).1):=by
    dsimp [G]
    rw [Matrix.sub_mulVec,←Matrix.mulVec_mulVec,originalShortTagChartChangeRead851 T U E F x,originalShortTagChartRead851 T E x]
    funext b
    change (E x).1 b+_-(E x).1 b=_
    ring
  have hKG:Kf*G=0:=by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    rw [Matrix.toLin'_apply,Matrix.toLin'_apply,←Matrix.mulVec_mulVec,hg,Matrix.zero_mulVec,hK]
  have hQG:Qr*G=0:=by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    rw [Matrix.toLin'_apply,Matrix.toLin'_apply,←Matrix.mulVec_mulVec,hg,Matrix.zero_mulVec]
    exact hQ _ (fun r=>originalShortTagPathRoot851 _ _ _ (U.rootPath r))
  have hDG:d1*G=0:=by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    rw [Matrix.toLin'_apply,Matrix.toLin'_apply,←Matrix.mulVec_mulVec,hg,Matrix.zero_mulVec,hD]
  exact originalShortTagFixedIntegral851 Kf Qr d1 J J' G 1 M hJ hs hKG hQG hDG hM v α A hA
#print axioms originalShortTagActualLaw851
end
end XuGap.NativeSchwartz
