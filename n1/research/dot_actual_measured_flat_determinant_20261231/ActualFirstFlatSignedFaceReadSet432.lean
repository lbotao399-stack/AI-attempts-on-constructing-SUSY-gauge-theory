import ActualFirstSignedPhysicalFaceAnchor432
import ActualFirstFlatParentActive432
import ActualFirstReferenceFineAffineStructuralPotential432
import ActualFirstAllSignedAffineHZero432

/-! Complete actual first direct four-side stored link set, and
its exact signed image as the true positive based square. This
uses the physical stored link predecessor, NOT a rotated parent
or inferred numerical nonzero derivative. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualSixPhysicalRows851
open scoped BigOperators
variable (N:ℕ+)

def actualFirstPhysicalFaceReadSet432
    (x:Paper.Lattice (N*2))(i j:Fin 4):Finset (FineLink N):=
  {(x,i),(x+Paper.unitStep i,j),(x+Paper.unitStep j,i),(x,j)}

theorem actualFirstPhysicalFaceReadSetExact432
    (x:Paper.Lattice (N*2))(i j:Fin 4):
    (actualOccupiedPaperReadList x [.inl i,.inl j,.inr i,.inr j]).toFinset=
      actualFirstPhysicalFaceReadSet432 N x i j:=by
  have h1:x+Paper.unitStep i+Paper.unitStep j-Paper.unitStep i=
      x+Paper.unitStep j:=by abel
  have h2:x+Paper.unitStep j-Paper.unitStep j=x:=by abel
  simp [actualOccupiedPaperReadList,actualOccupiedPaperPositiveRead,
    actualOccupiedPaperEnd,actualFirstPhysicalFaceReadSet432,h1,h2]

/-- The four stored physical links of a signed translated face
are exactly those of the canonical positive square at its true
lower corner. Numerical oriented curvature still reads original
ordered route: this theorem identifies the support SET only. -/
theorem actualFirstSignedPhysicalFaceReadSet432
    (h:ActualFirstSignedChannel432)(center:Paper.Lattice N)
    (x:Paper.Lattice (N*2))(i j:Fin 4):
    (actualFirstPhysicalFaceReadSet432 N x i j).image
      (actualFirstSignedFineStoredAt432 N h center)=
      actualFirstPhysicalFaceReadSet432 N
        (actualFirstSignedPhysicalFaceBase432 N h center x i j) (h.1 i) (h.1 j):=by
  classical
  simp only [actualFirstPhysicalFaceReadSet432,Finset.image_insert,Finset.image_singleton,
    actualFirstSignedFineStoredAt432]
  rw [actualFirstSignedFineSiteAtUnit432,actualFirstSignedFineSiteAtUnit432]
  cases hi:h.2 i <;> cases hj:h.2 j <;>
    simp only [actualFirstSignedPhysicalFaceBase432,hi,hj,Bool.false_eq_true,
      if_false,if_true,sub_zero]
  all_goals
    ext e
    simp only [Finset.mem_insert,Finset.mem_singleton]
    constructor <;> intro he
    all_goals
      rcases he with h0|h0|h0|h0
      all_goals
        subst e
        first
        | exact Or.inl (by congr 1 <;> abel)
        | exact Or.inr (Or.inl (by congr 1 <;> abel))
        | exact Or.inr (Or.inr (Or.inl (by congr 1 <;> abel)))
        | exact Or.inr (Or.inr (Or.inr (by congr 1 <;> abel)))

/-- Actual native reference direct face stored set maps to the
physical cut chart. This is the actual four read roster used by
raw affine dF, not a different face-base approximation. -/
theorem actualFirstNativeReadListPhysical432
    (cutFine:Paper.Lattice (N*2))(x:Site (N*2).val)(p:List Step):
    (routeStoredLinks x p).map (fun e=>(siteEquiv (N*2) cutFine e.1,e.2))=
      actualOccupiedPaperReadList (siteEquiv (N*2) cutFine x) p:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    rcases s with i|i
    · simp only [routeStoredLinks,routeStoredLink,List.map_cons,
        actualOccupiedPaperReadList,actualOccupiedPaperPositiveRead,
        actualOccupiedPaperEnd,stepEnd,ih,advance_equal]
    · have hr:siteEquiv (N*2) cutFine (retreat x i)=
          siteEquiv (N*2) cutFine x-Paper.unitStep i:=by
        have h:=advance_equal (N*2) cutFine (retreat x i) i
        rw [advance_retreat] at h
        exact eq_sub_of_add_eq h.symm
      simp only [routeStoredLinks,routeStoredLink,List.map_cons,
        actualOccupiedPaperReadList,actualOccupiedPaperPositiveRead,
        actualOccupiedPaperEnd,stepEnd,ih,hr]

variable (M:ℕ+)
local notation "F"=>RegisteredFace (N*2).val

/-- Every true positive physical four-side read in the actual
signed face square lies in the literal actual signed parent
potential. This discharges the hRead on F parent selection. -/
theorem actualFirstSignedFlatFineParentRead432
    (cutFine:Paper.Lattice (N*2))(center:Paper.Lattice N)(R:ℕ)
    (h:ActualFirstSignedChannel432)(p:F):
    let x:=siteEquiv (N*2) cutFine p.1
    let i:=orderedFaceAxis p.2 0
    let j:=orderedFaceAxis p.2 1
    let y:=actualFirstSignedPhysicalFaceBase432 N h center x i j
    ∀e∈actualOccupiedPaperReadList y [.inl (h.1 i),.inl (h.1 j),.inr (h.1 i),.inr (h.1 j)],
      e∈actualFirstSignedFineParentPotential432 N cutFine center R h p:=by
  dsimp
  intro e he
  let x:=siteEquiv (N*2) cutFine p.1
  let i:=orderedFaceAxis p.2 0
  let j:=orderedFaceAxis p.2 1
  have he':e∈actualFirstPhysicalFaceReadSet432 N
      (actualFirstSignedPhysicalFaceBase432 N h center x i j) (h.1 i) (h.1 j):=by
    rw [←actualFirstPhysicalFaceReadSetExact432]
    exact List.mem_toFinset.mpr he
  rw [←actualFirstSignedPhysicalFaceReadSet432] at he'
  rcases Finset.mem_image.mp he' with ⟨d,hd,hde⟩
  rw [←hde]
  apply Finset.mem_image.mpr
  refine ⟨d,?_,rfl⟩
  rw [←actualFirstPhysicalFaceReadSetExact432] at hd
  have hn:=List.mem_toFinset.mp hd
  rw [←actualFirstNativeReadListPhysical432 N cutFine p.1 (nativeSelectedFaceRoute i j)] at hn
  rcases List.mem_map.mp hn with ⟨l,hl,hld⟩
  unfold actualFirstReferenceFinePhysicalPotential432
  apply Finset.mem_image.mpr
  refine ⟨l,?_,hld⟩
  unfold actualFirstReferenceFineNativePotential432
  exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_insert_self _ _,
    List.mem_toFinset.mpr hl⟩

theorem actualFirstOrderedFaceAxesDistinct432 (I:HistTwo):
    orderedFaceAxis I 0≠orderedFaceAxis I 1:=by
  have h:1<I.val.card:=by rw [I.property]; omega
  exact ne_of_lt (by simpa [orderedFaceAxis] using I.val.min'_lt_max'_of_card h)

theorem actualFirstPhysicalUnitStepNonzero432 (x:Paper.Lattice (N*2))(i:Fin 4):
    x+Paper.unitStep i≠x:=by
  intro h
  have he: x i+(1:ZMod (N*2).val)=x i:=by
    simpa [Paper.unitStep,Pi.add_apply] using congrFun h i
  have hz:(1:ZMod (N*2).val)=0:=by
    exact add_left_cancel (he.trans (add_zero _).symm)
  have hn:1<(N*2).val:=by
    have h:=N.pos
    change 1<N.val*2
    omega
  letI : Fact (1<(N*2).val):=⟨hn⟩
  have hv:=congrArg ZMod.val hz
  simp [ZMod.val_one] at hv

/-- Actual all-signed F parent indeed selected on EVERY genuine
flat physical tree. No hRead or numerical derivative premise. -/
theorem actualFirstFlatFineParentSelectedActual432
    (L:ℕ)(cutN:Paper.Lattice N)(r:ℝ)
    (T:ActualStationaryPaperTree (N*2))(hT:ActualPermittedTreePrefix432 T)
    (cutFine:Paper.Lattice (N*2))(center:Paper.Lattice N)(R:ℕ)
    (h:ActualFirstSignedChannel432)(p:F):
    actualCompoundSelectedRow N M L (actualFirstEmptySeeds432 M) cutN r
      (actualFirstFlatTreeMask432 N T)
      (actualFirstSignedFineParentPotential432 N cutFine center R h) p=true:=by
  let i:=orderedFaceAxis p.2 0
  let j:=orderedFaceAxis p.2 1
  let y:=actualFirstSignedPhysicalFaceBase432 N h center (siteEquiv (N*2) cutFine p.1) i j
  apply actualFirstFlatFineParentSelected432 N M L cutN r T hT _ p y
    (h.1 i) (h.1 j) 0
  · exact fun hEq=>actualFirstOrderedFaceAxesDistinct432 p.2 (h.1.injective hEq)
  · exact actualFirstPhysicalUnitStepNonzero432 N y (h.1 j)
  · exact actualFirstSignedFlatFineParentRead432 N cutFine center R h p

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstSignedPhysicalFaceReadSet432
#print axioms Step17Source.Occupied.HardTwo.actualFirstSignedFlatFineParentRead432
