import XuGap.ActualDiagonalPointBandBounds
import XuGap.MultipletTransport
noncomputable section
open scoped InnerProductSpace
namespace XuGap
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} (F:ContinuumFields S.resolution ι)
  (hPoint:∀ i x y u v,(F.form i).read (x+y) (S.translate y u) (S.translate y v)=
    (F.form i).read x u v)

include hPoint in
theorem actualCanonicalPointBlock_translatePair (i:ι) (x y:Momentum) (j k:ℕ) (u v:H):
    ⟪S.move y u,actualCanonicalPointBlock F i (x+y) j k (S.move y v)⟫_ℂ =
      ⟪u,actualCanonicalPointBlock F i x j k v⟫_ℂ:=by
  rw [actualCanonicalPointBlock_read,actualCanonicalPointBlock_read]
  have h1 (m:ℕ) (a:H): (⟨S.resolution.band m (S.move y a),
       S.resolution.band_smooth m (S.move y a)⟩:S.resolution.smooth)=
       S.translate y ⟨S.resolution.band m a,S.resolution.band_smooth m a⟩:=by
    apply Subtype.ext
    change S.resolution.band m (S.move y a)=S.move y (S.resolution.band m a)
    exact congrArg (fun A:H→L[ℂ]H=>A a) (S.move_symbol (slice_bounded m) y).eq.symm
  rw [h1,h1,hPoint]

include hPoint in
theorem actualCanonicalPointBlock_translate (i:ι) (x y:Momentum) (j k:ℕ):
    actualCanonicalPointBlock F i (x+y) j k=
      S.move y*actualCanonicalPointBlock F i x j k*S.move (-y):=by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply]
  have h:=actualCanonicalPointBlock_translatePair F hPoint i x y j k (S.move (-y) u) (S.move (-y) v)
  have hm (a:H):S.move y (S.move (-y) a)=a:=by
    rw [←ContinuousLinearMap.mul_apply,←S.move_add,add_neg_cancel,S.move_zero]
    rfl
  rw [hm,hm] at h
  rw [h]
  simpa only [neg_neg] using S.move_inner (-y) u (actualCanonicalPointBlock F i x j k (S.move (-y) v))

#print axioms XuGap.actualCanonicalPointBlock_translatePair
#print axioms XuGap.actualCanonicalPointBlock_translate
end XuGap
