import ActualPortMarkedSignedReader432
/-! Exact inverse of the native Fourier source map on one chiral sector.
A target lower sigma vector v is NOT the same old lower spin label:
its old unsigned ket is -Jv and already-signed Reader0 ket is Jv.
Upper source is coefficient conjugated. No division or phase. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
set_option maxHeartbeats 800000

def actualPortSigmaUpperSigned432(v:n→ℂ):Bool×Ket n:=
  (false,WithLp.toLp 2 (fun i=>star (v i)))

def actualPortSigmaLowerSigned432(J:Op n)(v:n→ℂ):Bool×Ket n:=
  (true,acts J (WithLp.toLp 2 v))

theorem actualPortSigmaUpperSignedInverse432(J:Op n)(v:n→ℂ):
    actualPortSignedReaderVector432 J (actualPortSigmaUpperSigned432 v)=v:=by
  unfold actualPortSignedReaderVector432 actualPortSigmaUpperSigned432 actualPortSignedReaderUnsign432
    actualPortOldReaderVector432 actualPortMarkedUpperReaderSource432
  simp

theorem actualPortSigmaUpperSignedKey432(s:Finset n)(v:n→ℂ)(hv:∀i∈s,v i=0):
    let w:=actualPortSigmaUpperSigned432 v
    acts (cutM sᶜ) w.2=if w.1 then 0 else w.2:=by
  change acts (cutM sᶜ) (WithLp.toLp 2 (fun i=>star (v i)))=WithLp.toLp 2 (fun i=>star (v i))
  apply PiLp.ext
  intro i
  rw [cut_apply]
  by_cases hi:i∈s
  · simp [hi,hv i hi]
  · simp [hi]

theorem actualPortSigmaLowerSignedInverse432(s:Finset n)(J:Op n)(hSq:J*J= -cutM s)
    (v:n→ℂ)(hv:∀i∉s,v i=0):
    actualPortSignedReaderVector432 J (actualPortSigmaLowerSigned432 J v)=v:=by
  unfold actualPortSignedReaderVector432 actualPortSigmaLowerSigned432 actualPortSignedReaderUnsign432 actualPortOldReaderVector432
  simp only [if_true]
  rw [←act_neg]
  change (acts J (acts (-J) (WithLp.toLp 2 v))).ofLp=v
  rw [←act_mul,mul_neg,hSq,neg_neg]
  funext i
  rw [cut_apply]
  by_cases hi:i∈s
  · simp [hi]
  · simp [hi,hv i hi]

theorem actualPortSigmaLowerSignedKey432(s:Finset n)(J:Op n)(hLeft:∀i j,i∉s→J i j=0)(v:n→ℂ):
    let w:=actualPortSigmaLowerSigned432 J v
    acts (cutM sᶜ) w.2=if w.1 then 0 else w.2:=by
  change acts (cutM sᶜ) (acts J (WithLp.toLp 2 v))=0
  apply PiLp.ext
  intro i
  rw [cut_apply]
  by_cases hi:i∈s
  · simp [hi]
  · rw [if_pos (Finset.mem_compl.mpr hi)]
    change (∑j,J i j*v j)=0
    apply sum_eq_zero
    intro j hj
    rw [hLeft i j hi,zero_mul]

theorem actualPortSigmaLowerSignedSite432 {S:Type*}(site:n→S)(J:Op n)
    (hLocal:∀i j,site i≠site j→J i j=0)(y:S)(v:n→ℂ)(hv:∀i,site i≠y→v i=0):
    ∀i,site i≠y→(actualPortSigmaLowerSigned432 J v).2.ofLp i=0:=by
  intro i hi
  change ∑j,J i j*v j=0
  apply sum_eq_zero
  intro j hj
  by_cases h:site j=y
  · rw [hLocal i j (by intro h0;exact hi (h0.trans h)),zero_mul]
  · rw [hv j h,mul_zero]

end
end Paper
#print axioms Paper.actualPortSigmaUpperSignedInverse432
#print axioms Paper.actualPortSigmaUpperSignedKey432
#print axioms Paper.actualPortSigmaLowerSignedInverse432
#print axioms Paper.actualPortSigmaLowerSignedKey432
#print axioms Paper.actualPortSigmaLowerSignedSite432
