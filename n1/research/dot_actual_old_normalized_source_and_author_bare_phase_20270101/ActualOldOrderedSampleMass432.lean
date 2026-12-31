import ActualOldSelectedFrameBondSource432

/-! Actual ordered J-fold connector sample mass on the true
lifted patch index. Fix the first J−1 offset digits; the last
four-vector is determined by the summed offset. Repeated
samples retained in sum, only bound their mass by L^-4.
No physical torus endpoint injectivity assumed. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators
variable (L J p:ℕ)(hodd:2*((L-1)/2)=L-1)(hp:0<p)
  (hcap:(J+1)*((L-1)/2)≤(p-1)/2)

def actualOldOffsetPrefix432(d:ActualOldOffsetChoice432 L (J+1)):ActualOldOffsetChoice432 L J:=
  fun k i=>d k.castSucc i

def actualOldOrderedSamplePatch432(d:ActualOldOffsetChoice432 L (J+1)):ActualOldFramePatchIndex432 p:=
  actualOldSamplePatchIndex432 L (J+1) p hodd hp hcap d

theorem actualOldOrderedSamplePrefixPatchInjective432:
    Function.Injective (fun d:ActualOldOffsetChoice432 L (J+1)=>
      (actualOldOffsetPrefix432 L J d,actualOldOrderedSamplePatch432 L J p hodd hp hcap d)):=by
  intro d e h
  have hpre:=congrArg Prod.fst h
  have hpatch:=congrArg Prod.snd h
  have hoff:actualOldOrderedOffset432 L (J+1) d=actualOldOrderedOffset432 L (J+1) e:=by
    rw [←actualOldSamplePatchOffset432 L (J+1) p hodd hp hcap d,
      ←actualOldSamplePatchOffset432 L (J+1) p hodd hp hcap e]
    exact congrArg (actualOldFramePatchOffset432 p) hpatch
  funext k i
  refine Fin.lastCases ?_ (fun k=>?_) k
  · apply Fin.ext
    have hsum:=congrFun hoff i
    unfold actualOldOrderedOffset432 at hsum
    rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc] at hsum
    have hp: (∑ j:Fin J,(((d j.castSucc i).val:ℤ)-(((L-1)/2:ℕ):ℤ)))=
      ∑ j:Fin J,(((e j.castSucc i).val:ℤ)-(((L-1)/2:ℕ):ℤ)):=by
      apply Finset.sum_congr rfl
      intro j _
      have h:=congrFun (congrFun hpre j) i
      simp only [actualOldOffsetPrefix432] at h
      rw [h]
    rw [hp] at hsum
    omega
  · exact congrFun (congrFun hpre k) i

theorem actualOldOrderedSampleFiberCount432(x:ActualOldFramePatchIndex432 p):
    (Finset.univ.filter (fun d:ActualOldOffsetChoice432 L (J+1)=>
      actualOldOrderedSamplePatch432 L J p hodd hp hcap d=x)).card≤L^(4*J):=by
  classical
  let A:=Finset.univ.filter (fun d:ActualOldOffsetChoice432 L (J+1)=>
      actualOldOrderedSamplePatch432 L J p hodd hp hcap d=x)
  have hi:∀ d∈A,∀ e∈A,actualOldOffsetPrefix432 L J d=actualOldOffsetPrefix432 L J e→d=e:=by
    intro d hd e he h
    apply actualOldOrderedSamplePrefixPatchInjective432 L J p hodd hp hcap
    exact Prod.ext h ((Finset.mem_filter.mp hd).2.trans (Finset.mem_filter.mp he).2.symm)
  rw [←Finset.card_image_of_injOn hi]
  exact (Finset.card_le_univ _).trans_eq (actualOldOffsetChoiceCard432 L J)

theorem actualOldOrderedSampleMass432(hL:0<L)(x:ActualOldFramePatchIndex432 p):
    ∑d:ActualOldOffsetChoice432 L (J+1),
      (if actualOldOrderedSamplePatch432 L J p hodd hp hcap d=x then
        actualOldOffsetWeight432 L (J+1) d else 0)≤((L:ℝ)^4)⁻¹:=by
  classical
  simp only [←Finset.sum_filter,actualOldOffsetWeight432,Finset.sum_const,nsmul_eq_mul,
    actualOldOffsetChoiceCard432]
  have hC:=actualOldOrderedSampleFiberCount432 L J p hodd hp hcap x
  have hc:((Finset.univ.filter (fun d:ActualOldOffsetChoice432 L (J+1)=>
      actualOldOrderedSamplePatch432 L J p hodd hp hcap d=x)).card:ℝ)≤(L:ℝ)^(4*J):=by exact_mod_cast hC
  have hpos:0<(L:ℝ):=by exact_mod_cast hL
  calc
    _≤(L:ℝ)^(4*J)*((L:ℝ)^(4*(J+1)))⁻¹:=mul_le_mul_of_nonneg_right hc (by positivity)
    _=((L:ℝ)^4)⁻¹:=by
      rw [show 4*(J+1)=4*J+4 by omega,pow_add]
      field_simp [hpos.ne']
      ring

end Step17Source.Occupied.Marked
