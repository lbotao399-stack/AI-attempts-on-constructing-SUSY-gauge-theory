import Step05ActualNativeJetRootAbsorption432

/-! Exact uniform before-period pointwise cover majorant for the original
physical numbered curvature coefficient. The rooted mass theorem
is used with L=1, same actual fine lattice; each actual weight≥1.
This supplies actual dominated convergence of fixed lifted leaves,
not a postulated convergence callback. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix.Norms.L2Operator
variable {n:ℕ}[NeZero n]
local instance beforePeriodMetric:PseudoMetricSpace (NativeSite n):=nativeCoarseMetric n

theorem rawTopNativeCovPolarBeforePeriodPoint432{k:ℕ}(η:ℝ)(hη:0<η)(x:Site n)(p:List Step)(i j:Fin 4)(c:Fin 3)
    (q:Fin k→RawTopNativePhysicalJetSlot432 n):
    |rawTopNativePhysicalPolarized432 (fun A=>rawTopPhysicalCovFaceCoeff432 A x p i j k c)
      (fun t=>rawTopNativePhysicalJetBasis432 (q t))|≤
      rawTopNativeJetTensorCap432 k c*rawTopNativeJetPolyCap432 k η*Real.exp (2*η)*Real.exp (η*(p.length:ℝ)):=by
  let ρ:=rawTopNativeJetAbsorbRate432 η k
  let f:=fun q:Fin k→RawTopNativePhysicalJetSlot432 n=>|rawTopNativePhysicalPolarized432
    (fun A=>rawTopPhysicalCovFaceCoeff432 A x p i j k c) (fun t=>rawTopNativePhysicalJetBasis432 (q t))|
  let w:=fun q:Fin k→RawTopNativePhysicalJetSlot432 n=>∏t:Fin k,Real.exp (ρ*dist
    (nativeCenteredParent (m:=n) 1 x) (nativeCenteredParent (m:=n) 1 (q t).1.1))
  have hρ:0≤ρ:=by unfold ρ rawTopNativeJetAbsorbRate432;positivity
  have hw(q:Fin k→RawTopNativePhysicalJetSlot432 n):1≤w q:=by
    unfold w
    calc
      (1:ℝ)=∏t:Fin k,(1:ℝ):=by simp
      _≤_:=Finset.prod_le_prod (fun t _=>by norm_num) (fun t _=>Real.one_le_exp (mul_nonneg hρ dist_nonneg))
  have h:∑q:Fin k→RawTopNativePhysicalJetSlot432 n,f q*w q≤_:=
    (rawTopNativePhysicalCovPolarAbsorbedMass432 (k:=k) (m:=n) 1 (by simp) η hη p i j c).1 x
  calc
    _=f q:=rfl
    _≤f q*w q:=le_mul_of_one_le_right (show 0≤f q from abs_nonneg _) (hw q)
    _≤∑q:Fin k→RawTopNativePhysicalJetSlot432 n,f q*w q:=Finset.single_le_sum
      (fun q _=>mul_nonneg (abs_nonneg _) (le_trans (by norm_num) (hw q))) (Finset.mem_univ q)
    _≤_:=h

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeCovPolarBeforePeriodPoint432
