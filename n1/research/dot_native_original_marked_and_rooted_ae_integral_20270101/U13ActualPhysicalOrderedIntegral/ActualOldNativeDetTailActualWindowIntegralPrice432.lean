import ActualOldNativeInverseAndOwnWindowCapsUnified432
import ActualOldNativeMidpointParentBoundUnified432
import ActualOldReversePhysicalAllWindowsUnified432
import ActualOldNativeSelectedCovarianceUnified432
import ActualOldNativeDetTailWeightedFromPhysicalGap432
import ActualOldNativeDetTailOrderedIntegralPrice432

/-! Exact ORIGINAL OLD native full covariance from actual selected
physical gap and weighted row capacities. Same B7 active windows,
U13 true full physical own-window roster, no independent inverse,
no hard2 geometry. Original active compression is after full Gram
with every boundary row retained. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix XuGap.Sprint19 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualPrincipalPathPower851 XuGap.ActualPhysicalWindowDecay851
  XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualPhysicalWindowResidual851
  XuGap.ActualSelectedCovarianceDerived851 XuGap.ActualRowColQuadratic851
  XuGap.ActualResolventExponential851
open MeasureTheory Set
open scoped BigOperators Matrix
variable (N M:ℕ+)(L:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "d"=>actualOldNativeColumnDist432 N M L
variable {Seed R:Type}[Fintype Seed][Fintype R]
local instance (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool) :
    DecidableEq (ActualOldOrdinaryActiveCol432 N M L sites r tree) := Classical.decEq _

theorem actualOldNativeWeightedRowEntryPrice432
    (A:Matrix Col Col ℝ)(σ K:ℝ)(hA:∀i,∑j,weightAbs d σ A i j≤K)(i j:Col):
    |A i j|≤K*Real.exp (-σ*d i j):=by
  have h:= (Finset.single_le_sum (fun j _=>weightAbsNonneg d σ A i j) (Finset.mem_univ j)).trans (hA i)
  unfold weightAbs at h
  calc
    _=(|A i j| * Real.exp (σ*d i j))*Real.exp (-σ*d i j):=by rw [mul_assoc,←Real.exp_add]; ring_nf; simp
    _≤_:=mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)
theorem actualOldNativeDetTailActualWindowIntegralPrice432
    (hLfit:0<L)(hNM:N.val=L*M.val)
    (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(hr:200≤r)
    (tree:Link N.val→Bool)(A:Rows Col R)(m M0 ρ B:ℝ)
    (hm:0<m)(hM:m<M0)(hρ:0<ρ)(hB:0≤B)
    (hL:(fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A-
      m•(1:Matrix Col Col ℝ)).PosSemidef)
    (hU:(M0•(1:Matrix Col Col ℝ)-
      fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A).PosSemidef)
    (haR:∀i,∑j,weightAbs d ρ (fullSelectedGram
      (actualOldOrdinaryNativeWindows432 N M L sites r tree) A) i j≤B)
    (haC:∀j,∑i,weightAbs d ρ (fullSelectedGram
      (actualOldOrdinaryNativeWindows432 N M L sites r tree) A) i j≤B)

    (i x:Col)(k:ℕ)(p:Fin k→Col):
    let w:=actualOldOrdinaryNativeWindows432 N M L sites r tree
    let G:=fullSelectedGram w A
    let O:=actualOldReversePhysicalAllWindows432 (N:=N) L r
    let γ:=splitRate ρ (1+B/M0) ((M0-m)/M0)
    let KR:=splitConstant ρ (1+B/M0) ((M0-m)/M0)*actualOldNativeInverseShellCap432 L γ
    let σ:=min (ρ/2) (γ/4)
    let KE:=Real.exp (-σ*(r/25))*B*KR
    let f:=fun u:ℝ=>actualFirstWindowResolventWord432 G O u i x k p
    IntegrableOn f (Set.Ioi 0) ∧
    |∫u in Set.Ioi (0:ℝ),f u|≤(KR*KE/M0)*(KE/M0)^k*Real.exp (-σ*(d i x+actualOldNativeDetWordDistance432 d x i k p)):=by
  classical
  let w:=actualOldOrdinaryNativeWindows432 N M L sites r tree
  let G:=fullSelectedGram w A
  let O:=actualOldReversePhysicalAllWindows432 (N:=N) L r
  let γ:=splitRate ρ (1+B/M0) ((M0-m)/M0)
  let KR:=splitConstant ρ (1+B/M0) ((M0-m)/M0)*actualOldNativeInverseShellCap432 L γ
  let σ:=min (ρ/2) (γ/4)
  let KE:=Real.exp (-σ*(r/25))*B*KR
  have hMp:=hm.trans hM
  have hW:1≤1+B/M0:=by linarith [div_nonneg hB hMp.le]
  have hq:0<(M0-m)/M0:=div_pos (by linarith) hMp
  have hql:(M0-m)/M0<1:=(div_lt_iff₀ hMp).mpr (by linarith)
  have hγ:0<γ:=actualSplitRatePositive _ _ _ hρ hW hq hql
  have hKR:0≤KR:=by
    let i0:Col:=Classical.choice (inferInstance:Nonempty Col)
    have h0:=actualOldNativeDetTailWeightedFromPhysicalGap432 N M L hLfit hNM sites r hr tree A m M0 0 ρ B hm hM (by norm_num) hρ hB hL hU haR haC
    have hh:0≤M0⁻¹*KR:=by
      have hh0:0≤∑j:Col,weightAbs d σ (actualRtilde G O 0) i0 j:=
        Finset.sum_nonneg (fun j _=>weightAbsNonneg d σ _ i0 j)
      have hh1:=hh0.trans (h0.1.1 i0)
      simpa [KR,γ,mul_assoc] using hh1
    exact nonneg_of_mul_nonneg_right hh (inv_pos.mpr hMp)
  have hKE:0≤KE:=by dsimp [KE];positivity
  have hR:∀u:ℝ,0≤u→∀i j,|actualRtilde G O u i j|≤(KR/(M0+u))*Real.exp (-σ*d i j):=by
    intro u hu i j
    have h:=actualOldNativeDetTailWeightedFromPhysicalGap432 N M L hLfit hNM sites r hr tree A m M0 u ρ B hm hM hu hρ hB hL hU haR haC
    have hp:0<M0+u:=by linarith
    have hR:=actualOldNativeWeightedRowEntryPrice432 N M L (actualRtilde G O u) σ _ h.1.1 i j
    refine hR.trans_eq ?_
    dsimp [KR,γ]
    rw [div_eq_mul_inv]
    ring
  have hE:∀u:ℝ,0≤u→∀i j,|actualDefect G O u i j|≤(KE/(M0+u))*Real.exp (-σ*d i j):=by
    intro u hu i j
    have h:=actualOldNativeDetTailWeightedFromPhysicalGap432 N M L hLfit hNM sites r hr tree A m M0 u ρ B hm hM hu hρ hB hL hU haR haC
    have hE:=actualOldNativeWeightedRowEntryPrice432 N M L (actualDefect G O u) σ _ h.2.1 i j
    refine hE.trans_eq ?_
    dsimp [KE,KR,σ,γ]
    rw [div_eq_mul_inv]
    ring
  exact actualOldNativeDetTailWindowWordIntegralPrice432 G O m M0 hm hMp hL d σ KR KE hKR hKE hR hE i x k p

end Step17Source.Occupied.Marked
end
#print axioms Step17Source.Occupied.Marked.actualOldNativeWeightedRowEntryPrice432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetTailActualWindowIntegralPrice432
