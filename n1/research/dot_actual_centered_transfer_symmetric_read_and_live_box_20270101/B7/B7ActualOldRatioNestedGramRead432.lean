import B7ActualOldCrossAffinePotentialGeometry432
import B7ActualOldOptionalCurrentReadDispatcherFromSixAffine432

/-! Exact nested structural matrix-product closure of original
ratio coefficients. ratioFullReads is only the ordered chain
vertices. For every left position of E=A Csym−I (and linear
A aBar+j), all structurally possible Gram-neighbor physical
columns are required, then THEIR own physical windows. This
is one genuine extra adjacency layer, not transitive global
matrix inversion. No matrix-only column adds explicit Z.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualGeneratedAffineMask851
  XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualPhysicalWindowResidual851 XuGap.ActualSelectedWindowMean851
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}{I Seed J:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype Seed]
  [Fintype J][DecidableEq J]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
variable (R:ℕ)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
local notation "Col"=>ActualOldFineCol432 N.val
local notation "Row"=>ActualOldAllChannelInputRow432 N M

/-- Actual possibly nonzero full selected Gram row: diagonal
identity completion plus each co-column of a true possible
selected row. Both columns must be active in that row. -/
def actualOldAffineGramNeighborRoster432(q:Col):Finset Col:=by
  classical
  exact insert q ((Finset.univ.filter fun a:Row=>
    actualOldAffineRowSelected432 T R sites r tree a=true∧
      q∈actualOldAffineActivePotential432 T R sites r tree a).biUnion
      (actualOldAffineActivePotential432 T R sites r tree))

variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
  (v:ActualPhysicalRowScalars)(cutC:Paper.Lattice M)(UF:Config N.val)
variable (dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "Rows0"=>actualOldOrdinarySelectedRowsOnPhysicalChartTotal432 T steps row v cutC R
  sites r tree UF dchart cfrozen χfrozen
local notation "w"=>actualOldOrdinaryNativeWindows432 N M step.L sites r tree
local notation "Gram"=>fullSelectedGram w Rows0

/-- Exact structural coefficient zero for ANY impossible
selected row or inactive column; true raw L outside potential
is supplied by the actual direct old six/affine physical source.
No test of evaluated coefficient. -/
theorem actualOldAffineSelectedCoeffOutside432(a:Row)(q:Col)
    (h:¬(actualOldAffineRowSelected432 T R sites r tree a=true∧
      q∈actualOldAffineActivePotential432 T R sites r tree a)):
    w.coeff Rows0 a q=0:=by
  classical
  by_cases hs:actualOldAffineRowSelected432 T R sites r tree a=true
  · by_cases hact:actualActiveLink sites step.L r tree q.1=true
    · have hp:q.1∉actualOldAffinePotentialPhysical432 T R a:=by
        intro hp
        apply h
        exact ⟨hs,by simp [actualOldAffineActivePotential432,hact,hp]⟩
      have he:=actualOldSelectedLOutsidePotential432 T R steps row v cutC sites r tree
        UF dchart cfrozen χfrozen a q hp
      simp [Windows.coeff,he]
    · simp [Windows.coeff,actualOldOrdinaryNativeWindows432,actualOldOrdinaryActiveCols432,hact]
  · have he:Rows0.L a q=0:=by
      change (if actualOldAffineRowSelected432 T R sites r tree a then
        actualOldAllChannelRawLTotal432 T steps row v V cutC R a q else 0)=0
      simp [hs]
    simp [Windows.coeff,he]

theorem actualOldAffineGramNeighborOutside432(q k:Col)
    (h:k∉actualOldAffineGramNeighborRoster432 T R sites r tree q):
    Gram q k=0:=by
  have hne:q≠k:=fun eq=>h (by simp [actualOldAffineGramNeighborRoster432,eq])
  unfold fullSelectedGram
  simp only [hne,and_false,if_false,add_zero]
  apply Finset.sum_eq_zero
  intro a _
  by_cases hs:actualOldAffineRowSelected432 T R sites r tree a=true∧
      q∈actualOldAffineActivePotential432 T R sites r tree a
  · have hk:k∉actualOldAffineActivePotential432 T R sites r tree a:=by
      intro hk
      exact h (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩,hk⟩))
    rw [actualOldAffineSelectedCoeffOutside432 T R sites r tree steps row v cutC UF dchart cfrozen χfrozen
      a k (fun h=>hk h.2),mul_zero]
  · rw [actualOldAffineSelectedCoeffOutside432 T R sites r tree steps row v cutC UF dchart cfrozen χfrozen
      a q hs,zero_mul]

/-- Original chain's actual left E positions (all but terminal
j) or linear residual root. Ordered multiplicity stays in
the numerical RatioLabel; support alone may union duplicates. -/
def actualOldRatioLeftGramPositions432(loc:J↪Col):RatioLabel Col J→List Col
  | .linear i=>[loc i]
  | .quadratic i j x l=>loc i::(x::l).dropLast

/-- Need every chain position plus all true structural Gram
neighbors of left product roots. The latter each need their
own window; this closes E=A Csym and A aBar without arbitrarily
recursive matrix source. -/
def actualOldRatioFullNestedColumns432(loc:J↪Col)(q:RatioLabel Col J):Finset Col:=
  (ratioFullReads loc q).toFinset ∪
    ((actualOldRatioLeftGramPositions432 loc q).toFinset.biUnion
      (actualOldAffineGramNeighborRoster432 T R sites r tree))

variable (w0:Windows J Col)(tc rsel:ℝ)

/-- The actual ratio/determinant full physical roster contains
identity-completed inactive columns too. Register the literal
full midpoint window at q independently of whether it is
active. This is the same patch as w0 at its active centers,
not a different covariance. Pure matrix source adds no Z. -/
def actualOldAffinePaddedColumnFullCurrent432(q:Col):
    ActualOldCurrentReadPacket432 N.val M.val J:=
  let Q:=(actualOldReversePhysicalAllWindows432 (N:=N) step.L r).patch q
  let P:=actualOldAffinePacketBiUnion432 Q
    (actualOldAffineWindowPrimitive432 T cutC R sites r tree tc rsel)
  actualOldCurrentReadPacketUnion432
    { (actualOldAffinePacketCurrent432 T w0 P) with z:=∅ } {columns:=Q}

theorem actualOldAffinePaddedColumnNoZ432(q:Col):
    (actualOldAffinePaddedColumnFullCurrent432 T R sites r tree cutC w0 tc rsel q).z=∅:=by
  simp [actualOldAffinePaddedColumnFullCurrent432,actualOldCurrentReadPacketUnion432]

/-- Determinant covariance-tail factors are the SAME A Csym
product. Every cyclic left root, including original start,
needs the same structural Gram-neighbor layer. Window-tail
A Rtilde products use the target's own full patch (literal
actualProductColumn); no new global sum is required there. -/
def actualOldDetCovarianceNestedColumns432(i:Col)(k:ℕ)(p:Fin k→Col):Finset Col:=
  let X:=insert i ((List.ofFn p).toFinset)
  X∪X.biUnion (actualOldAffineGramNeighborRoster432 T R sites r tree)

/-- True same-tree empty-seed flat Gram depends on actual
physical potential geometry (no current moving raw or UF
value). The actual copied flat field is identity; complete
tree/tag/selector geometric reads still belong to original
flat reference registration. Keep all structurally possible
incident rows including those inactive on the current raw
seed chart; do NOT use the current selected mask to prune
flat reference support. -/
def actualOldFlatGramStructuralColumns432(q:Col):Finset Col:=by
  classical
  exact insert q ((Finset.univ.filter fun a:Row=>
      q.1∈actualOldAffinePotentialPhysical432 T R a).biUnion
    (fun a=>(actualOldAffinePotentialPhysical432 T R a).product Finset.univ))

def actualOldFlatPaddedColumnGeometry432(q:Col):Finset Col:=
  let P:=(actualOldReversePhysicalAllWindows432 (N:=N) step.L r).patch q
  P∪P.biUnion (actualOldFlatGramStructuralColumns432 T R)

def actualOldDetFlatStructuralColumns432(p:ActualFirstPhysicalDeterminantLabel432 (Link N.val)):
    Finset Col:=
  match p with
  | .localPair e=>((({e}:Finset (Link N.val)).product Finset.univ)).biUnion
      (actualOldFlatPaddedColumnGeometry432 T R r)
  | .windowTail ref i x k w=>if ref then
      ((actualFirstPhysicalDeterminantReads432 (.windowTail ref i x k w)).toFinset).biUnion
        (actualOldFlatPaddedColumnGeometry432 T R r) else ∅
  | .covarianceTail _ _ _=>∅

end
end Step17Source.Occupied.Marked
