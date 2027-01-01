import ActualOldNativeDetWindowLocalGaugeTrace432
/-! Exact actual negative-log local paired determinant value is
unchanged under a true per-link SU(2) block conjugacy of the same
current midpoint principal matrix. Same reference Aflat on both
sides. Integrability of the paired differences is supplied by
literal positive floors; divergent individual inverses not split. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01
open Matrix MeasureTheory Set
open scoped Matrix BigOperators
set_option maxHeartbeats 2000000
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "Col" => Link N.val×Fin 3
variable (L:ℕ)(r:ℝ)(e:Link N.val)
local notation "Q" => actualOldNativeDetPhysicalLinkWindow432 L r e
local instance : DecidableEq Q:=Classical.decEq _
local notation "a" => actualOldNativeDetPhysicalPatchEmbedding432 L r e

theorem actualOldNativeDetWindowLocalGaugeLog432
    (A A' Aflat:Matrix Col Col ℝ)(g:Link N.val→SU2)(m:ℝ)(hm:0<m)
    (hA:(A-m•(1:Matrix Col Col ℝ)).PosSemidef)
    (hA':(A'-m•(1:Matrix Col Col ℝ)).PosSemidef)
    (hF:(Aflat-m•(1:Matrix Col Col ℝ)).PosSemidef)
    (hCov:A'.submatrix a a=actualOldNativePhysicalColorBlock432 (fun x:Q=>g x.val)*
      (A.submatrix a a)*(actualOldNativePhysicalColorBlock432 (fun x:Q=>g x.val))ᵀ):
    actualOldNativeDetLocalPairNegativeLog432 L r A' Aflat e=
      actualOldNativeDetLocalPairNegativeLog432 L r A Aflat e:=by
  let f:=fun (c:Fin 3)(u:ℝ)=>actualOldNativeDetWindowResolventDiag432 L r Aflat u (e,c)-
    actualOldNativeDetWindowResolventDiag432 L r A u (e,c)
  let f':=fun (c:Fin 3)(u:ℝ)=>actualOldNativeDetWindowResolventDiag432 L r Aflat u (e,c)-
    actualOldNativeDetWindowResolventDiag432 L r A' u (e,c)
  have hInt(c:Fin 3):IntegrableOn (f c) (Ioi 0):=
    actualOldNativeDetLocalDiagDiffL1432 L r A Aflat m hm hA hF (e,c)
  have hInt'(c:Fin 3):IntegrableOn (f' c) (Ioi 0):=
    actualOldNativeDetLocalDiagDiffL1432 L r A' Aflat m hm hA' hF (e,c)
  change (∑c:Fin 3,(1/2:ℝ)*(∫u in Ioi (0:ℝ),f' c u))=
    ∑c:Fin 3,(1/2:ℝ)*(∫u in Ioi (0:ℝ),f c u)
  rw [←Finset.mul_sum,←Finset.mul_sum]
  congr 1
  rw [←integral_finsetSum Finset.univ (fun c _=>hInt' c),←integral_finsetSum Finset.univ (fun c _=>hInt c)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  dsimp [f,f']
  simp only [Finset.sum_sub_distrib]
  rw [actualOldNativeDetWindowLocalGaugeTrace432 L r e A A' g m u hm hu.le hA hA' hCov]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetWindowLocalGaugeLog432
