import ActualOldNativeCompactLogHaarChart432
/-! Literal raw original compact-log coordinate on active links of the
same fixed selected chart, inactive extension zero. On the actual
positive affine Pauli ball the raw coordinate is EXACTLY the old
held coordinate, not merely a linear approximation. Actual raw angle
also equals the held vector radius. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualGeneratedAffineMask851 XuGap.Sprint19 XuGap.ActualRepairCompactAngle851
 XuGap.ActualNativeCurvatureChord851
open scoped BigOperators
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
variable (N M:ℕ+)(L:ℕ)
local instance b1RawAffChartN : NeZero N.val:=⟨N.ne_zero⟩
local instance b1RawAffChartM : NeZero M.val:=⟨M.ne_zero⟩
local instance b1RawAffChartMetric : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed R:Type}[Fintype Seed][Fintype R](sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
local notation "Iact"=>ActualOldOrdinaryActiveCol432 N M L sites r tree
local notation "Jact"=>NativeActiveLinkSlot432 N M L sites r tree
local instance b1RawAffChartEq:DecidableEq Iact:=Classical.decEq _
local notation "curryAct"=>actualOldNativeActiveColorCurry432 N M L sites r tree
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M L sites r tree

def actualOldNativeRawActiveCoordinate432(Ubar U:Config N.val)(q:Link N.val×Fin 3):ℝ:=
  if actualActiveLink sites L r tree q.1 then
    actualOldCompactLogVector432 (U q.1*(Ubar q.1)⁻¹) q.2 else 0

variable (A:Rows (Link N.val×Fin 3) R)(g:ℝ)(z:ActualOldOrdinaryActiveCol432 N M L sites r tree→ℝ)(Ubar UF:Config N.val)
local notation "Uheld"=>actualHeldNativeField Win A g Ubar UF (actualFrozenLink sites L r tree) z
local notation "w"=>curryAct ((Win).mean A+g•z)

theorem actualOldNativeRawActiveChartCoordinate432
    (hChart:w∈Set.univ.pi (fun _:Jact=>lieOpenBall))(q:Link N.val×Fin 3):
    actualOldNativeRawActiveCoordinate432 N M L sites r tree Ubar Uheld q=
      actualHeldCoordinate Win A g z q:=by
  classical
  rcases q with ⟨e,c⟩
  unfold actualOldNativeRawActiveCoordinate432
  by_cases he:actualActiveLink sites L r tree e=true
  · rw [if_pos he]
    let k:Jact:=⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩
    have hw:actualOldNativePauliRadius432 (w k)<Real.pi/2:=by
      rw [actualOldNativePauliRadiusRebind432]
      exact hChart k (Set.mem_univ _)
    have hread:=actualOldNativeActiveRelativeHeldRead432 N M L sites r tree A g z Ubar UF k
    have hrel:Uheld e=actualFrameExpGroup (w k)*Ubar e:=hread
    have hc:=actualOldNativeRelativePauliChart432 (Ubar e) (w k) hw
    have hh:angle (Uheld e*(Ubar e)⁻¹)<Real.pi/2:=by
      rw [hrel]
      have hH:actualFrameExpGroup (w k)*Ubar e*(Ubar e)⁻¹∈actualOldNativePauliHemisphere432:=hc.1
      exact Real.arccos_lt_pi_div_two.mpr hH
    have hlog:=actualOldNativeCompactLogPauliExact432 (Uheld e*(Ubar e)⁻¹) hh
    have hlog2:actualOldNativeRelativePauliLog432 (Ubar e) (Uheld e)=w k:=by rw [hrel];exact hc.2
    change actualOldNativePauliLog432 (Uheld e*(Ubar e)⁻¹)=w k at hlog2
    rw [←hlog,hlog2]
    exact (actualOldNativeActiveRelativeHeldCoordinate432 N M L sites r tree A g z k c).symm
  · rw [if_neg he]
    unfold actualHeldCoordinate
    have hnone:¬∃i,(Win).loc i=(e,c):=by
      rintro ⟨i,hi⟩
      have h:(Win).loc i∈(Win).active:=(Win).live i
      rw [hi] at h
      exact he (Finset.mem_filter.mp h).2
    rw [dif_neg hnone]
theorem actualOldNativeRawActiveChartAngle432
    (hChart:w∈Set.univ.pi (fun _:Jact=>lieOpenBall))(e:Jact):
    angle (Uheld e.val*(Ubar e.val)⁻¹)=actualOldNativePauliRadius432 (w e):=by
  have hr:actualOldNativePauliRadius432 (w e)<Real.pi/2:=by
    rw [actualOldNativePauliRadiusRebind432]
    exact hChart e (Set.mem_univ _)
  have hh:=actualOldNativeActiveRelativeHeldRead432 N M L sites r tree A g z Ubar UF e
  change Uheld e.val=actualFrameExpGroup (w e)*Ubar e.val at hh
  rw [hh]
  have he:actualFrameExpGroup (w e)*Ubar e.val*(Ubar e.val)⁻¹=actualFrameExpGroup (w e):=by group
  rw [he]
  unfold angle
  rw [actualOldNativeFrameRealPart432]
  exact Real.arccos_cos (show 0≤actualOldNativePauliRadius432 (w e) from Real.sqrt_nonneg _)
    (by linarith [Real.pi_pos])
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawActiveChartCoordinate432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawActiveChartAngle432
