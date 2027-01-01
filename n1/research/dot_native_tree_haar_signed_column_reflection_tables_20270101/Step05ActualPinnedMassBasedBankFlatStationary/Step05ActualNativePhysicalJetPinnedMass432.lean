import Step05ActualNativePhysicalJetPinnedRoots432

/-! True physical transported face numbered tensor mass with one
external stored link pinned. Root count is paid by the original
path+face occurrences, so no periodic volume factor appears. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix.Norms.L2Operator BigOperators
variable {n m:ℕ}[NeZero n][NeZero m]
local instance jetPinnedMetric:PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
local notation "S" => RawTopNativePhysicalJetSlot432 n

theorem rawTopNativePhysicalCovPolarPinnedMass432{k:ℕ}(L:ℕ)(hn:n=L*m)(ρ:ℝ)(hρ:0≤ρ)
    (p:List Step)(i j:Fin 4)(c:Fin 3)(s:Fin k)(q0:S):
    let len:=p.length+4
    let D:ℝ:=(k:ℝ)*rawTopNativePhysicalJetColorCap432
    let BP:ℝ:=(2:ℝ)^k/(k.factorial:ℝ)*
      (‖rawTopColorCoeffCLM432 c‖*‖rawTopLieProjectionCLM432‖*
        ((((2*p.length+4:ℕ):ℝ)*D)^k/(k.factorial:ℝ)))
    (∑x:Site n,∑q:(Fin k→S),if q s=q0 then
      |rawTopNativePhysicalPolarized432 (fun A=>rawTopPhysicalCovFaceCoeff432 A x p i j k c)
        (fun t=>rawTopNativePhysicalJetBasis432 (q t))| *
      ∏t:Fin k,Real.exp (ρ*dist (nativeCenteredParent (m:=m) L x) (nativeCenteredParent (m:=m) L (q t).1.1)) else 0)≤
      (len:ℝ)*(((3*len:ℕ):ℝ)^k*BP*(Real.exp (ρ*(len:ℝ)))^k):=by
  classical
  intro len D BP
  let roots:Finset (Site n):=Finset.univ.filter (fun x=>q0.1∈rawTopNativeCovReadLinks432 x p i j)
  let w:=fun (x:Site n)(q:Fin k→S)=>
    |rawTopNativePhysicalPolarized432 (fun A=>rawTopPhysicalCovFaceCoeff432 A x p i j k c)
      (fun t=>rawTopNativePhysicalJetBasis432 (q t))| *
      ∏t:Fin k,Real.exp (ρ*dist (nativeCenteredParent (m:=m) L x) (nativeCenteredParent (m:=m) L (q t).1.1))
  let F:=fun x:Site n=>∑q:Fin k→S,if q s=q0 then w x q else 0
  let C:=((3*len:ℕ):ℝ)^k*BP*(Real.exp (ρ*(len:ℝ)))^k
  have hD:0≤D:=mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _=>norm_nonneg _))
  have hBP:0≤BP:=by unfold BP;positivity
  have hC:0≤C:=by unfold C;positivity
  have hW(x:Site n)(q:Fin k→S):0≤w x q:=by unfold w;positivity
  have hF(x:Site n):F x≤C:=by
    unfold F
    exact (Finset.sum_le_sum (fun q _=>show (if q s=q0 then w x q else 0)≤w x q from
      by split <;> simp [hW])).trans
      (rawTopNativePhysicalCovPolarRootMass432 L hn ρ hρ x p i j c)
  have hZero(x:Site n)(hx:x∉roots):F x=0:=by
    unfold F
    apply Finset.sum_eq_zero
    intro q _
    by_cases hq:q s=q0
    · rw [if_pos hq]
      have hh:(q s).1∉rawTopNativeCovReadLinks432 x p i j:=by
        rw [hq]
        simpa [roots] using hx
      unfold w
      rw [rawTopNativePhysicalCovPolarZeroOutside432 q x p i j c s hh,abs_zero,zero_mul]
    · simp [hq]
  have hsum:(∑x:Site n,F x)=∑x∈roots,F x:=by
    exact (Finset.sum_subset (Finset.subset_univ _) (fun x _ hx=>hZero x hx)).symm
  have hcard:roots.card≤len:=rawTopNativeCovPinnedRootCount432 p i j q0.1
  change (∑x:Site n,F x)≤(len:ℝ)*C
  rw [hsum]
  refine (Finset.sum_le_sum (fun x _=>hF x)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hC
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePhysicalCovPolarPinnedMass432
