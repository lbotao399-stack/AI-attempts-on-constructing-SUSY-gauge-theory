import ActualCountablePathReadAgreement432

/-! Correct between-fill finite path anchor when the actual
base→base or same-fill shape may be a structural automorphism.
Use the original actual same-field coefficient/read agreement to
remove that automorphism. No false identity assumption. Source
candidate on exact original countable path read type. -/
namespace Step17Source.Occupied.Marked
noncomputable section

theorem actualRegionalCorrectedAnchorTriangleJan02
    {A B C:Type}(f00:A≃A)(f0z:A≃B)(f0w:A≃C)(fzz:B≃B)(fzw:B≃C)
    (hs:∀r,fzz (f0z r)=f0z (f00 r))
    (hb:∀r,fzw (f0z r)=f0w (f00 r))(p:A):
    fzw (fzz.symm (f0z (f00.symm p)))=f0w (f00.symm p):=by
  have hq:fzz.symm (f0z (f00.symm p))=f0z (f00.symm (f00.symm p)):=by
    apply fzz.injective
    rw [Equiv.apply_symm_apply,hs,Equiv.apply_symm_apply]
  rw [hq,hb,Equiv.apply_symm_apply]

variable {I J Read:Type}{A B:ActualCountableColorPath I J Read}{agree:Read→Prop}
variable (self:ActualCountablePathReadAgreement432 A A (fun _=>True))
variable (between:ActualCountablePathReadAgreement432 A B agree)

/-- The genuine self map preserves both its selected coefficient
and exact read list; hence inverse self then between is a valid
between-fill read on the original A path. -/
theorem actualRegionalCorrectedBetweenCoefficientJan02(i:I)(j:J)
    (p:A.Path i j)(q:B.Path i j)
    (hshape:between.shape i j ((self.shape i j).symm p)=q)
    (hread:∀e∈A.reads i j p,agree e):
    A.coeff i j p=B.coeff i j q:=by
  let p0: A.Path i j:=(self.shape i j).symm p
  have hp:self.shape i j p0=p:=Equiv.apply_symm_apply _ _
  have h0:=self.coefficient i j p0 (fun _ _=>True.intro)
  have hr:=self.sameReads i j p0
  rw [hp] at h0 hr
  have h1:=between.coefficient i j p0 (fun e he=>hread e (hr ▸ he))
  rw [hshape] at h1
  exact h0.symm.trans h1

end
end Step17Source.Occupied.Marked
