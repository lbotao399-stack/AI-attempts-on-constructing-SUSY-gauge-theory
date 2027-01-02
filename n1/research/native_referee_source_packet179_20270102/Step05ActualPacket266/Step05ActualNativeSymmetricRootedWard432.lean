import Step05ActualNativeRootedTensorPolarization432
import Step05ActualNativeSymRootedAnchoredMass432

/-! Exact finite numbered Ward receiver for a true homogeneous rooted
polynomial. A genuine additive gauge direction annihilates every
polarized slot, including repeated physical labels. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators
variable {R J:Type}[Fintype R][Fintype J][DecidableEq J]
variable {k:ℕ}

def rawTopNativeSymRootedML432(T:R→(Fin k→J)→ℝ):MultilinearMap ℝ (fun _:Fin k=>J→ℝ) ℝ:=
  (k.factorial:ℝ)⁻¹ • ∑σ:Equiv.Perm (Fin k),(rawTopNativeRootedTensorML432 T).domDomCongr σ

theorem rawTopNativeSymRootedMLPolar432(T:R→(Fin k→J)→ℝ)(v:Fin k→J→ℝ):
    rawTopNativeSymRootedML432 T v=
      (∑S:Finset (Fin k),(-1:ℝ)^(k-S.card)*rawTopNativeTensorPolynomial432 T (∑t∈S,v t))/(k.factorial:ℝ):=by
  have h(w:J→ℝ):rawTopNativeRootedTensorML432 T (fun _=>w)=rawTopNativeTensorPolynomial432 T w:=
    rawTopNativeRootedTensorMLRead432 T (fun _=>w)
  simp_rw [←h,rawTopNativePolarMultilinearSum432]
  unfold rawTopNativeSymRootedML432
  simp only [MultilinearMap.smul_apply,MultilinearMap.sum_apply,MultilinearMap.domDomCongr_apply,smul_eq_mul]
  ring

theorem rawTopNativeSymRootedMLBasis432(T:R→(Fin k→J)→ℝ)(q:Fin k→J):
    rawTopNativeSymRootedML432 T (fun t=>Pi.single (q t) 1)=rawTopNativeSymRootedCoefficient432 T q:=by
  unfold rawTopNativeSymRootedML432 rawTopNativeSymRootedCoefficient432
  simp only [MultilinearMap.smul_apply,MultilinearMap.sum_apply,MultilinearMap.domDomCongr_apply,smul_eq_mul]
  simp_rw [rawTopNativeRootedTensorMLUnit432]
  simp only [Function.comp_def]; ring

theorem rawTopNativeSymRootedWardSlot432(T:R→(Fin k→J)→ℝ)(s:Fin k)(v:Fin k→J→ℝ)(g:J→ℝ)
    (hG:∀w:J→ℝ,rawTopNativeTensorPolynomial432 T (w+g)=rawTopNativeTensorPolynomial432 T w):
    rawTopNativeSymRootedML432 T (Function.update v s g)=0:=by
  rw [rawTopNativeSymRootedMLPolar432]
  have h:=rawTopNativePolarAbsentSlot432 s
    (fun S=>rawTopNativeTensorPolynomial432 T (∑t∈S,Function.update v s g t))
    (fun S hS=>by rw [Finset.sum_insert hS,Function.update_self,add_comm];exact hG _)
  rw [h,zero_div]

theorem rawTopNativeSymRootedWardCoefficient432(T:R→(Fin k→J)→ℝ)(s:Fin k)(q:Fin k→J)(g:J→ℝ)
    (hG:∀w:J→ℝ,rawTopNativeTensorPolynomial432 T (w+g)=rawTopNativeTensorPolynomial432 T w):
    (∑j:J,g j*rawTopNativeSymRootedCoefficient432 T (Function.update q s j))=0:=by
  let M:=rawTopNativeSymRootedML432 T
  let v:Fin k→J→ℝ:=fun t=>Pi.single (q t) 1
  have hg:g=∑j:J,g j • (Pi.single j 1:J→ℝ):=by
    funext j
    simp [Pi.single_apply]
  have h:=rawTopNativeSymRootedWardSlot432 T s v g hG
  change M (Function.update v s g)=0 at h
  rw [hg,M.map_update_sum] at h
  have he(j:J):M (Function.update v s (g j • (Pi.single j 1:J→ℝ)))=
      g j*rawTopNativeSymRootedCoefficient432 T (Function.update q s j):=by
    rw [M.map_update_smul]
    have hq:Function.update v s (Pi.single j 1)=fun t=>Pi.single (Function.update q s j t) 1:=by
      funext t
      by_cases ht:t=s
      · subst t;simp
      · simp [Function.update_of_ne ht,v]
    rw [hq]
    exact congrArg (fun z:ℝ=>g j*z) (rawTopNativeSymRootedMLBasis432 T (Function.update q s j))
  simpa only [he] using h
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeSymRootedMLPolar432
#print axioms Step17Source.Occupied.Marked.rawTopNativeSymRootedWardSlot432
#print axioms Step17Source.Occupied.Marked.rawTopNativeSymRootedWardCoefficient432
