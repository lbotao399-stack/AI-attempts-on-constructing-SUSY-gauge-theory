import Step05ActualNativePhysicalJetRootDistance432
import Step05ActualNativePhysicalJetPolarPrice432

/-! Exact finite rooted absolute mass of the actual transported
curvature polarized tensor. The support is the actual ordered
path+face roster with its repeated occurrences; counting distinct
read links only for the upper bound, all numbered external slots
remain independent. Uniform in physical period. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix.Norms.L2Operator BigOperators
variable {n m:ℕ}[NeZero n][NeZero m]
local instance jetMassMetric:PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
local notation "S" => RawTopNativePhysicalJetSlot432 n

theorem rawTopNativePhysicalCovPolarRootMass432{k:ℕ}(L:ℕ)(hn:n=L*m)(ρ:ℝ)(hρ:0≤ρ)
    (x:Site n)(p:List Step)(i j:Fin 4)(c:Fin 3):
    let len:=p.length+4
    let D:ℝ:=(k:ℝ)*rawTopNativePhysicalJetColorCap432
    let BP:ℝ:=(2:ℝ)^k/(k.factorial:ℝ)*
      (‖rawTopColorCoeffCLM432 c‖*‖rawTopLieProjectionCLM432‖*
        ((((2*p.length+4:ℕ):ℝ)*D)^k/(k.factorial:ℝ)))
    ∑q:(Fin k→S),
      |rawTopNativePhysicalPolarized432 (fun A=>rawTopPhysicalCovFaceCoeff432 A x p i j k c)
        (fun t=>rawTopNativePhysicalJetBasis432 (q t))| *
      ∏t:Fin k,Real.exp (ρ*dist (nativeCenteredParent (m:=m) L x) (nativeCenteredParent (m:=m) L (q t).1.1))≤
      ((3*len:ℕ):ℝ)^k*BP*(Real.exp (ρ*(len:ℝ)))^k:=by
  classical
  intro len D BP
  let H:Finset S:=(rawTopNativeCovReadLinks432 x p i j).toFinset.product Finset.univ
  let good:Finset (Fin k→S):=Finset.univ.filter (fun q=>∀t,q t∈H)
  let w:=fun q:Fin k→S=>
      |rawTopNativePhysicalPolarized432 (fun A=>rawTopPhysicalCovFaceCoeff432 A x p i j k c)
        (fun t=>rawTopNativePhysicalJetBasis432 (q t))| *
      ∏t:Fin k,Real.exp (ρ*dist (nativeCenteredParent (m:=m) L x) (nativeCenteredParent (m:=m) L (q t).1.1))
  have hGood(q:Fin k→S):q∈good↔∀t,q t∈H:=by simp [good]
  have hH(q:S):q∈H↔q.1∈rawTopNativeCovReadLinks432 x p i j:=by simp [H]
  have hZero(q:Fin k→S)(hq:q∉good):w q=0:=by
    rw [hGood] at hq
    push_neg at hq
    obtain ⟨t,ht⟩:=hq
    have hh:(q t).1∉rawTopNativeCovReadLinks432 x p i j:=fun h=>ht ((hH _).mpr h)
    unfold w
    rw [rawTopNativePhysicalCovPolarZeroOutside432 q x p i j c t hh,abs_zero,zero_mul]
  have hcard:H.card≤3*len:=by
    unfold H
    change ((rawTopNativeCovReadLinks432 x p i j).toFinset ×ˢ (Finset.univ:Finset (Fin 3))).card≤_
    rw [Finset.card_product,Finset.card_univ,Fintype.card_fin]
    have h:=List.toFinset_card_le (rawTopNativeCovReadLinks432 x p i j)
    rw [rawTopNativeCovReadLinksLength432] at h
    exact (Nat.mul_le_mul_right 3 h).trans_eq (by unfold len;omega)
  let E:↥good→(Fin k→↥H):=fun q t=>⟨q.val t,(hGood _).mp q.property t⟩
  have hInj:Function.Injective E:=by
    intro a b h
    apply Subtype.ext
    funext t
    exact congrArg Subtype.val (congrFun h t)
  have hgood:good.card≤(3*len)^k:=by
    have h:=Fintype.card_le_of_injective E hInj
    rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at h
    exact h.trans (Nat.pow_le_pow_left hcard _)
  have hD:0≤D:=mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _=>norm_nonneg _))
  have hBP:0≤BP:=by unfold BP;positivity
  have hBound(q:Fin k→S)(hq:q∈good):w q≤BP*(Real.exp (ρ*(len:ℝ)))^k:=by
    have hp:|rawTopNativePhysicalPolarized432 (fun A=>rawTopPhysicalCovFaceCoeff432 A x p i j k c)
        (fun t=>rawTopNativePhysicalJetBasis432 (q t))|≤BP:=
      rawTopNativePhysicalCovPolarUniform432 q x p i j c
    have he(t:Fin k):Real.exp (ρ*dist (nativeCenteredParent (m:=m) L x) (nativeCenteredParent (m:=m) L (q t).1.1))≤Real.exp (ρ*(len:ℝ)):=by
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ hρ
      simpa [len] using rawTopNativeCovJetReadDistance432 L hn x p i j (q t).1 ((hH _).mp ((hGood _).mp hq t))
    have hprod:∏t:Fin k,Real.exp (ρ*dist (nativeCenteredParent (m:=m) L x) (nativeCenteredParent (m:=m) L (q t).1.1))≤
        (Real.exp (ρ*(len:ℝ)))^k:=by
      refine (Finset.prod_le_prod (fun _ _=>Real.exp_nonneg _) (fun t _=>he t)).trans_eq ?_
      simp
    exact mul_le_mul hp hprod (Finset.prod_nonneg (fun _ _=>Real.exp_nonneg _)) hBP
  have hsum:(∑q:Fin k→S,w q)=∑q∈good,w q:=by
    exact (Finset.sum_subset (Finset.subset_univ _) (fun q _ hq=>hZero q hq)).symm
  change (∑q:Fin k→S,w q)≤_
  rw [hsum]
  refine (Finset.sum_le_sum (fun q hq=>hBound q hq)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  have hh:(good.card:ℝ)≤((3*len:ℕ):ℝ)^k:=by exact_mod_cast hgood
  exact (mul_le_mul_of_nonneg_right hh (mul_nonneg hBP (pow_nonneg (Real.exp_nonneg _) _))).trans_eq (by ring)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePhysicalCovPolarRootMass432
