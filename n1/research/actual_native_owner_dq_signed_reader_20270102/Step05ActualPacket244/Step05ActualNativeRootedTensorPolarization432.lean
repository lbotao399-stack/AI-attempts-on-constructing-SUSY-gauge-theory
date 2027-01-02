import Step05ActualNativePolarMultilinearExact432
import Step05ActualNativeNumberedTensorForce432

/-! Exact numbered symmetric polarization of the *rooted* scalar
tensor polynomial: each permutation of the physical strike slots
is retained, including repeated coordinates. This gives the same
coarse mesh coefficient read, not an independent fitted bank. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators
variable {R J:Type}[Fintype R][Fintype J][DecidableEq J]
variable {k:ℕ}

def rawTopNativeRootedTensorML432(T:R→(Fin k→J)→ℝ):MultilinearMap ℝ (fun _:Fin k=>J→ℝ) ℝ:=
    ∑r:R,∑q:Fin k→J,T r q • (MultilinearMap.mkPiAlgebra ℝ (Fin k) ℝ).compLinearMap
      (fun i=>LinearMap.proj (q i))

theorem rawTopNativeRootedTensorMLRead432(T:R→(Fin k→J)→ℝ)(v:Fin k→J→ℝ):
    rawTopNativeRootedTensorML432 T v=∑r:R,∑q:Fin k→J,T r q*∏t:Fin k,v t (q t):=by
  unfold rawTopNativeRootedTensorML432
  simp only [MultilinearMap.sum_apply,MultilinearMap.smul_apply,MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply,LinearMap.proj_apply,smul_eq_mul]

theorem rawTopNativeRootedTensorMLUnit432(T:R→(Fin k→J)→ℝ)(p:Fin k→J):
    rawTopNativeRootedTensorML432 T (fun t=>Pi.single (p t) 1)=∑r:R,T r p:=by
  rw [rawTopNativeRootedTensorMLRead432]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    have h:∃t,q t≠p t:=by
      by_contra hn
      apply hq
      funext t
      by_contra ht
      exact hn ⟨t,ht⟩
    obtain ⟨t,ht⟩:=h
    rw [Finset.prod_eq_zero (Finset.mem_univ t) (by simp [Pi.single_apply,ht]),mul_zero]
  · simp

theorem rawTopNativeRootedTensorPolarization432(T:R→(Fin k→J)→ℝ)(p:Fin k→J):
    (∑U:Finset (Fin k),(-1:ℝ)^(k-U.card)*
      rawTopNativeTensorPolynomial432 T (∑t∈U,Pi.single (p t) 1))/(k.factorial:ℝ)=
        (∑σ:Equiv.Perm (Fin k),∑r:R,T r (p∘σ))/(k.factorial:ℝ):=by
  have h(v:J→ℝ):rawTopNativeRootedTensorML432 T (fun _=>v)=rawTopNativeTensorPolynomial432 T v:=
    rawTopNativeRootedTensorMLRead432 T (fun _=>v)
  simp_rw [←h]
  rw [rawTopNativePolarMultilinearSum432]
  simp_rw [rawTopNativeRootedTensorMLUnit432]
  rfl

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeRootedTensorPolarization432
