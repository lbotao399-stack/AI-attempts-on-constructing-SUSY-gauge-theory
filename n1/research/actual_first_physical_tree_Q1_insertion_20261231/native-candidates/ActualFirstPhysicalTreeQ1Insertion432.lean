import ActualFirstCommonCoverResidual432

/-! Exact physical first hard-fine local tree-edge gradient insertion.
For an internal edge the common-root gradient is zero; for a true
crossing edge the actual reference Q1 gradient is the SAME two
final-root difference. Subtract that exact physical coefficient on
one common local potential, not a new chart or fitted linear row. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
  (cutN:Paper.Lattice N)(cutOut:Paper.Lattice M)(Ucopy:Paper.GaugeField (N*2))
  (T:ActualFirstProtectedReferenceTable432 N M (I:=I) step hNM cutN (cutN+1) Ucopy)
  (tree:ActualStationaryPaperTree (N*2))

/-- Exact genuine physical root case of the stored raw hard fine
edge: same root internally, or the two actual final roots of the
true lifted crossing coarse bond. Source is actual compound parent
and permitted tree root geometry, not modular shortest crossing. -/
def ActualFirstTreeEdgeRootCase432 (e:FineLink N)
    (b:Option (Paper.Lattice M×Fin 4)):Prop:=
  match b with
  | none=>tree.root (e.1+Paper.unitStep e.2)=tree.root e.1
  | some q=>tree.root e.1=actualFirstRawHardCoarseRoot432 step.L cutN q.1 ∧
    tree.root (e.1+Paper.unitStep e.2)=
      actualFirstRawHardCoarseRoot432 step.L cutN (q.1+Paper.unitStep q.2)

theorem actualFirstTreeEdgeRootCase_aligned432 (e:FineLink N)
    (b:Option (Paper.Lattice M×Fin 4))
    (h:ActualFirstTreeEdgeRootCase432 step cutN tree e b):
    ActualFirstCommonRootAligned432 step cutN tree e b:=by
  cases b with
  | none=>trivial
  | some q=>exact h.1

/-- Genuine internal tree-root path has no gradient term. -/
theorem actualFirstTreeEdgeInternalInsert432 (A:FirstStationaryPotential (N*2))
    (φ:Paper.Lattice (N*2)→Fin 3→ℝ)(e:FineLink N)(c:Fin 3)
    (hTree:∀l∈actualOrdinaryStationaryTreeLinks tree,A (l,c)=0)
    (hsame:tree.root (e.1+Paper.unitStep e.2)=tree.root e.1):
    A (e,c)=actualPhysicalLinearPathRead432 (A-actualPhysicalGradient432 φ) c
      (tree.root e.1) (actualPhysicalTreeEdgePath432 tree e):=by
  rw [actualPhysicalLinearPathSub432,actualPhysicalTreeEdgePath_value432 tree A e c hTree,
    actualPhysicalGradientPath432,actualPhysicalTreeEdgePath_end432,hsame,sub_self,sub_zero]

/-- Actual crossing tree insertion: A_e−Q1(A)_b equals residual
path integral minus residual Q1, with the true physical same roots.
The single exact predictor analytic receipt is the existing
per-bond K1→rootedBond identity, not an arbitrary gradient source. -/
theorem actualFirstTreeEdgeCrossingInsert432
    (hK:ActualFirstReferenceK1RootedReceipt432 step hNM cutN cutOut Ucopy T)
    (A:FirstStationaryPotential (N*2))(φ:Paper.Lattice (N*2)→Fin 3→ℝ)
    (e:FineLink N)(b:Paper.Lattice M×Fin 4)(c:Fin 3)
    (hTree:∀l∈actualOrdinaryStationaryTreeLinks tree,A (l,c)=0)
    (hroot:ActualFirstTreeEdgeRootCase432 step cutN tree e (some b)):
    A (e,c)-actualFirstTableStationaryQ1_432 step hNM cutN cutOut Ucopy T
      actualFirstStationaryReferenceChannel432 A (b,c)=
    actualPhysicalLinearPathRead432 (A-actualPhysicalGradient432 φ) c
      (tree.root e.1) (actualPhysicalTreeEdgePath432 tree e)-
      actualFirstTableStationaryQ1_432 step hNM cutN cutOut Ucopy T
        actualFirstStationaryReferenceChannel432 (A-actualPhysicalGradient432 φ) (b,c):=by
  rw [actualPhysicalLinearPathSub432,actualPhysicalTreeEdgePath_value432 tree A e c hTree,
    actualPhysicalGradientPath432,actualPhysicalTreeEdgePath_end432,hroot.1,hroot.2,
    actualFirstTableReferenceQ1Sub432 step hNM cutN cutOut Ucopy T hK,
    actualFirstTableReferenceQ1Gradient432 step hNM cutN cutOut Ucopy T hK]
  ring

/-- Actual conservative numerical local coefficient from the true
P_e length and actual fixed per-bond pair/connector maximum. -/
def actualFirstTreeQ1LocalCost432 (e:FineLink N)(b:Option (Paper.Lattice M×Fin 4)):ℝ:=
  ((actualPhysicalTreeEdgePath432 tree e).length:ℝ)+
    match b with
    | none=>0
    | some q=>let D:=T.data actualFirstStationaryReferenceChannel432
        (actualFirstStationaryNativeBond432 cutOut q)
      2*(4*(actualFirstRecordPairMax432 D:ℝ)+step.L)

/-- Direct actual physical edge bound for the full first E1 gap.
True chosen local tree, complete actual predictor hard reads and
one common physical cover extension, all controlled by the same
outer positive Wilson curvature rows. Fixed first can pay the
conservative S² factor; no next-ratio sharp scaling is asserted. -/
theorem actualFirstPhysicalTreeQ1LocalEdgeBound432
    (cutHard:Paper.Lattice (N*2))
    (hK:ActualFirstReferenceK1RootedReceipt432 step hNM cutN cutOut Ucopy T)
    (A:FirstStationaryPotential (N*2))(e:FineLink N)(b:Option (Paper.Lattice M×Fin 4))(c:Fin 3)
    (hTree:∀l∈actualOrdinaryStationaryTreeLinks tree,A (l,c)=0)
    (hroot:ActualFirstTreeEdgeRootCase432 step cutN tree e b)
    (R S:ℕ)(hR:actualFirstCommonTreeQ1PrefixCap432 step hNM cutN cutOut Ucopy T tree e b+1≤R)
    (hside:2*R<(N*2).val)(hS:12*R+3≤S)
    (D:ℝ)(hD:0≤D)
    (hCurl:∀x:Paper.Lattice (N*2),
      (∃u:ActualPhysicalCoverRectLift432 S,actualPhysicalCoverPoint432 (tree.root e.1) u.val=x)→
      ∀p:HistTwo,∀a:Fin 3,|actualOrdinaryStationaryF1 A (x,p,a)|≤D):
    |A (e,c)|≤
      (match b with
       | none=>0
       | some q=>|actualFirstTableStationaryQ1_432 step hNM cutN cutOut Ucopy T
          actualFirstStationaryReferenceChannel432 A (q,c)|)+
      actualFirstTreeQ1LocalCost432 step hNM cutN cutOut Ucopy T tree e b*((S:ℝ)^2*D):=by
  let φ:=actualPhysicalCoverPotential432 A (tree.root e.1) R
  let δ:ℝ:=(S:ℝ)^2*D
  let B:=A-actualPhysicalGradient432 φ
  have hδ:0≤δ:=by dsimp [δ];positivity
  have hr:=actualFirstCommonCoverResidualBound432 step hNM cutN cutOut Ucopy T tree cutHard A e b
    (actualFirstTreeEdgeRootCase_aligned432 step cutN tree e b hroot) R S hR hside hS D hD hCurl
  have hline:|actualPhysicalLinearPathRead432 B c (tree.root e.1)
      (actualPhysicalTreeEdgePath432 tree e)|≤((actualPhysicalTreeEdgePath432 tree e).length:ℝ)*δ:=by
    apply actualPhysicalLinearPathReadBound432 _ _ _ _ _ hδ
    intro l hl
    exact hr l (Finset.mem_union_left _ (List.mem_toFinset.mpr hl)) c
  cases b with
  | none=>
    rw [actualFirstTreeEdgeInternalInsert432 tree A φ e c hTree hroot]
    simpa [actualFirstTreeQ1LocalCost432,B,δ] using hline
  | some q=>
    have hq:=actualFirstTableReferenceQ1ReadBound432 step hNM cutN cutOut Ucopy T hK B q c δ hδ
      (fun l hl a=>hr l (Finset.mem_union_right _ hl) a)
    have hEq:=actualFirstTreeEdgeCrossingInsert432 step hNM cutN cutOut Ucopy T tree hK A φ e q c hTree hroot
    let Q:=actualFirstTableStationaryQ1_432 step hNM cutN cutOut Ucopy T
      actualFirstStationaryReferenceChannel432 A (q,c)
    let QB:=actualFirstTableStationaryQ1_432 step hNM cutN cutOut Ucopy T
      actualFirstStationaryReferenceChannel432 B (q,c)
    let I:=actualPhysicalLinearPathRead432 B c (tree.root e.1) (actualPhysicalTreeEdgePath432 tree e)
    have he:A (e,c)=Q+I-QB:=by change A (e,c)-Q=I-QB at hEq;linarith
    change |A (e,c)|≤|Q|+actualFirstTreeQ1LocalCost432 step hNM cutN cutOut Ucopy T tree e (some q)*δ
    rw [he]
    let Dq:=T.data actualFirstStationaryReferenceChannel432 (actualFirstStationaryNativeBond432 cutOut q)
    have hline':|I|≤((actualPhysicalTreeEdgePath432 tree e).length:ℝ)*δ:=hline
    have hq':|QB|≤(4*(actualFirstRecordPairMax432 Dq:ℝ)+step.L)*(2*δ):=hq
    calc
      _≤|Q+I|+|QB|:=abs_sub _ _
      _≤|Q|+|I|+|QB|:=add_le_add_right (abs_add_le _ _) _
      _≤|Q|+((actualPhysicalTreeEdgePath432 tree e).length:ℝ)*δ+
          (4*(actualFirstRecordPairMax432 Dq:ℝ)+step.L)*(2*δ):=
        add_le_add (add_le_add_left hline' _) hq'
      _=_:=by simp [actualFirstTreeQ1LocalCost432,Dq] <;> ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstTreeEdgeInternalInsert432
#print axioms Step17Source.Occupied.Marked.actualFirstTreeEdgeCrossingInsert432
#print axioms Step17Source.Occupied.Marked.actualFirstPhysicalTreeQ1LocalEdgeBound432
