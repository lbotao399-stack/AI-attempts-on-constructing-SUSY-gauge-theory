import ActualOldNativePhysicalParentMetricUnified432

/-! Actual OLD fixed physical local patch incidence bound. Use the
proved old raw native parent metric/shell, actual active w, and
actual fineCenter for a genuine coarse row anchor; no independent
row-index count, no hard-two multiplicity. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeInverseShell851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualRepairCompatiblePair851
open scoped BigOperators
variable (N M:ℕ+)(L:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "d"=>actualOldNativeColumnDist432 N M L

def actualOldNativeLocalOverlapCap432(D:ℝ):ℕ:=
  ⌈Real.exp D*(Real.exp (1*(L:ℝ)/(L:ℝ))*nativeShellConstant (1/(L:ℝ)))⌉₊

theorem actualOldNativeParentBallCard432
    (hL:0<L)(hNM:N.val=L*M.val)(D:ℝ)(q0:Col):
    (Finset.univ.filter (fun i:Col=>d q0 i≤D)).card≤
      actualOldNativeLocalOverlapCap432 L D:=by
  classical
  let S:=Finset.univ.filter (fun i:Col=>d q0 i≤D)
  let C:=Real.exp (1*(L:ℝ)/(L:ℝ))*nativeShellConstant (1/(L:ℝ))
  have hshell:=actualOldNativeColumnShell432 N M L hL hNM 1 zero_lt_one q0
  have hs: (S.card:ℝ)*Real.exp (-D)≤C:=by
    calc
      _=∑ i∈S, Real.exp (-D):=by simp
      _≤∑ i∈S, Real.exp (-(1:ℝ)*d q0 i):=by
        apply Finset.sum_le_sum
        intro i hi
        have hd: d q0 i≤D := (Finset.mem_filter.mp hi).2
        apply Real.exp_le_exp.mpr
        linarith
      _≤∑i:Col,Real.exp (-(1:ℝ)*d q0 i):=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>Real.exp_nonneg _)
      _≤C:=hshell
  have hcard:(S.card:ℝ)≤Real.exp D*C:=by
    have hh:=mul_le_mul_of_nonneg_left hs (Real.exp_nonneg D)
    calc
      _=Real.exp D*((S.card:ℝ)*Real.exp (-D)):=by
        rw [←mul_assoc,mul_comm (Real.exp D) (S.card:ℝ),mul_assoc,←Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
      _≤_:=hh
  change S.card≤⌈Real.exp D*C⌉₊
  exact_mod_cast hcard.trans (Nat.le_ceil _)

def actualOldNativeParentAnchorCol432
    (hL:0<L)(hNM:N.val=L*M.val)(y:NativeSite M.val):Col:=
  ((fineCenter L hL hNM (fromNativeSite y),0),0)

theorem actualOldNativeParentAnchorColParent432
    (hL:0<L)(hNM:N.val=L*M.val)(y:NativeSite M.val):
    nativeCenteredParent (m:=M.val) L (actualOldNativeParentAnchorCol432 N M L hL hNM y).1.1=y:=by
  funext j
  have h:=fineCenterParent L hL hNM (fromNativeSite y)
  have he:=congrArg (fun u : Site M.val => ((coord u j).val:ZMod M.val)) h
  simpa [physicalParent,fromNativeSiteCoord,actualOldNativeParentAnchorCol432] using he

theorem actualOldNativePhysicalParentRowOverlap432
    {Seed R:Type}[Fintype Seed][Fintype R][DecidableEq R]
    (hL:0<L)(hNM:N.val=L*M.val)
    (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
    (patch:Col→Finset R)(anchor:R→NativeSite M.val)(D:ℝ)
    (hnear:∀i j,j∈patch i→
      dist (nativeCenteredParent (m:=M.val) L i.1.1) (anchor j)≤D)
    (j:R):
    ((actualOldOrdinaryNativeWindows432 N M L sites r tree).active.filter
      (fun i=>j∈patch i)).card≤actualOldNativeLocalOverlapCap432 L D:=by
  classical
  let q0:=actualOldNativeParentAnchorCol432 N M L hL hNM (anchor j)
  have hsub:((actualOldOrdinaryNativeWindows432 N M L sites r tree).active.filter
      (fun i=>j∈patch i))⊆Finset.univ.filter (fun i:Col=>d q0 i≤D):=by
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    have hh:=hnear i j (Finset.mem_filter.mp hi).2
    change dist (nativeCenteredParent (m:=M.val) L q0.1.1)
      (nativeCenteredParent (m:=M.val) L i.1.1)≤D
    rw [show nativeCenteredParent (m:=M.val) L q0.1.1=anchor j from
      actualOldNativeParentAnchorColParent432 N M L hL hNM (anchor j),dist_comm]
    exact hh
  exact (Finset.card_le_card hsub).trans
    (actualOldNativeParentBallCard432 N M L hL hNM D q0)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeParentBallCard432
#print axioms Step17Source.Occupied.Marked.actualOldNativeParentAnchorColParent432
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalParentRowOverlap432
