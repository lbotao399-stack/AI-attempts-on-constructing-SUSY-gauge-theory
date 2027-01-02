import Step05ActualNativePinnedLiftRootSum432

/-! Literal product of numbered physical curvature leaves sharing one
root. Each product is a term of the original C3/C4 coefficient
convolution; one specific numbered slot pins its own actual leaf.
All other leaves use their own ordered labels, including repeats. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators
variable {n:ℕ}[NeZero n]
def rawTopNativePinnedPhysicalPolarProduct432{r:ℕ}(k:Fin r→ℕ)
    (q:∀t:Fin r,Fin (k t)→RawTopNativeLiftedJetSlot432)
    (p:Fin r→List Step)(i j:Fin r→Fin 4)(c:Fin r→Fin 3)(x:Site n):ℝ:=
  ∏t:Fin r,rawTopNativePinnedPhysicalPolar432 (q t) (p t) (i t) (j t) (c t) x

theorem rawTopNativePinnedPhysicalPolarProductSum432{r:ℕ}(k:Fin r→ℕ)
    (q:∀t:Fin r,Fin (k t)→RawTopNativeLiftedJetSlot432)
    (p:Fin r→List Step)(i j:Fin r→Fin 4)(c:Fin r→Fin 3)
    (t:Fin r)(s:Fin (k t))(P:ℕ)(hn:2*P<n)
    (hP:∀z∈rawTopNativeLiftedPinnedRoots432 (q t s).1 (p t) (i t) (j t),∀a,|z a|≤(P:ℤ)):
    (∑x:Site n,rawTopNativePinnedPhysicalPolarProduct432 k q p i j c x)=
    ∑z∈rawTopNativeLiftedPinnedRoots432 (q t s).1 (p t) (i t) (j t),
      rawTopNativePinnedPhysicalPolarProduct432 k q p i j c
        (rawTopNativePeriodizeLiftSite432 (n:=n) z):=by
  classical
  rw [←Finset.sum_image (fun x hx y hy hxy=>rawTopNativeLiftSiteNoAlias432 P hn x y (hP x hx) (hP y hy) hxy)]
  rw [rawTopNativePinnedPeriodizedRoster432]
  symm
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs with hx
  · rfl
  · symm
    unfold rawTopNativePinnedPhysicalPolarProduct432
    apply Finset.prod_eq_zero (Finset.mem_univ t)
    exact rawTopNativePhysicalCovPolarZeroOutside432 _ x (p t) (i t) (j t) (c t) s hx

theorem rawTopNativePinnedPhysicalPolarProductSumCross432{r:ℕ}(k:Fin r→ℕ)
    (q:∀t:Fin r,Fin (k t)→RawTopNativeLiftedJetSlot432)
    (p:Fin r→List Step)(i j:Fin r→Fin 4)(c:Fin r→Fin 3)
    (t:Fin r)(s:Fin (k t))(P:ℕ)(m:ℕ)[NeZero m](hn:2*P<n)(hm:2*P<m)
    (hP:∀z∈rawTopNativeLiftedPinnedRoots432 (q t s).1 (p t) (i t) (j t),∀a,|z a|≤(P:ℤ))
    (hQ:∀u v a,|(q u v).1.1 a|≤(P:ℤ))
    (hPath:∀z∈rawTopNativeLiftedPinnedRoots432 (q t s).1 (p t) (i t) (j t),
      ∀u d,d∈rawTopNativeLiftedCovDescriptors432 z (p u) (i u) (j u)→∀a,|d.1.1 a|≤(P:ℤ)):
    (∑x:Site n,rawTopNativePinnedPhysicalPolarProduct432 k q p i j c x)=
    ∑x:Site m,rawTopNativePinnedPhysicalPolarProduct432 k q p i j c x:=by
  rw [rawTopNativePinnedPhysicalPolarProductSum432 k q p i j c t s P hn hP,
    rawTopNativePinnedPhysicalPolarProductSum432 k q p i j c t s P hm hP]
  apply Finset.sum_congr rfl
  intro z hz
  apply Finset.prod_congr rfl
  intro u _
  exact rawTopNativeCrossPeriodCovPolar432 P hn hm (q u) z (p u) (i u) (j u) (c u) (hQ u) (hPath z hz u)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePinnedPhysicalPolarProductSum432
#print axioms Step17Source.Occupied.Marked.rawTopNativePinnedPhysicalPolarProductSumCross432
