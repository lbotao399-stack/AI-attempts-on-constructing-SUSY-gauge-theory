import ActualOldNativeActiveLinkCompletion432
/-! Exact inverse of the affine active held chart on the actual
relative positive hemisphere, for any nonzero g and same fixed
mean/copy/frozen field. This does not assume covariance PosDef:
it is a setwise coordinate identity, useful for true branch
witness before Gaussian existence. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualGeneratedAffineMask851 XuGap.Sprint19
open scoped BigOperators
noncomputable section
variable (N M:ℕ+)(L:ℕ)
local instance b1ChartSurjN:NeZero N.val:=⟨N.ne_zero⟩
local instance b1ChartSurjM:NeZero M.val:=⟨M.ne_zero⟩
local instance b1ChartSurjMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed R:Type}[Fintype Seed][Fintype R](sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
local notation "Iact"=>ActualOldOrdinaryActiveCol432 N M L sites r tree
local notation "Jact"=>NativeActiveLinkSlot432 N M L sites r tree
local instance b1ChartSurjEq:DecidableEq Iact:=Classical.decEq _
local notation "curryAct"=>actualOldNativeActiveColorCurry432 N M L sites r tree
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M L sites r tree
variable (A:Rows (Link N.val×Fin 3) R)(g:ℝ)(Ubar UF:Config N.val)
theorem actualOldNativeActiveHeldChartSurjective432(hg:g≠0)(Uact:Jact→SU2)
    (hU:Uact∈actualOldNativeRelativeProductHemisphere432 (fun e:Jact=>Ubar e.val)):
    ∃z:Iact→ℝ,
      actualHeldNativeField Win A g Ubar UF (actualFrozenLink sites L r tree) z=
        actualOldNativeActiveLinkCompletion432 N M L sites r tree Ubar UF Uact ∧
      curryAct ((Win).mean A+g•z)∈Set.univ.pi (fun _:Jact=>lieOpenBall):=by
  let q:Jact→SU2:=fun e=>Ubar e.val
  let w:=actualOldNativeRelativeProductPauliLog432 q Uact
  let c:=(curryAct).symm w
  let z:Iact→ℝ:=fun i=>(c i-(Win).mean A i)/g
  have ha:(Win).mean A+g•z=c:=by
    funext i
    change (Win).mean A i+g*((c i-(Win).mean A i)/g)=c i
    field_simp [hg] <;> ring
  have hw:curryAct ((Win).mean A+g•z)=w:=by rw [ha];exact (curryAct).apply_symm_apply w
  refine ⟨z,?_,?_⟩
  · rw [←actualOldNativeActiveLinkCompletionHeld432 N M L sites r tree Ubar UF A g z,
      hw,actualOldNativeRelativeProductRecover432 q Uact hU]
  · rw [hw]
    intro e _
    exact actualOldNativePauliLogInBall432 (Uact e*(q e)⁻¹) (hU e (Set.mem_univ e))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeActiveHeldChartSurjective432
