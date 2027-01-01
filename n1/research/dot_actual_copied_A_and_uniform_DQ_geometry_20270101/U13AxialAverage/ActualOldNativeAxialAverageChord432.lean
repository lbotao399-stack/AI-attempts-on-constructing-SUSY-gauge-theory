import ActualOldNativeAxialFrameSlideChord432

/-! Actual positive rectangle axial average. Count true signed
swap faces before any summation using the actual p^5
fiber bound. Choosing one original root (any one of 24
fixed coordinate orders) pays (10.1) by p times physical
internal plaquette sum. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeCurvatureChord851
open scoped BigOperators
variable {n:ℕ}[NeZero n]

def actualOldRectInternalFacePrice432(U:Config n)(root:Site n)(p:ℕ)
    (f:ActualStationaryRectPoint432 p)(i j:Fin 4):ℝ:=by
  classical
  exact if i≠j ∧ actualOldRectInternalEdge432 p f i ∧ actualOldRectInternalEdge432 p f j then
    chord (plaquetteGroup U (actualOldFramePatchSite432 root p f) i j) else 0

def actualOldRectOrderedFaceSum432(U:Config n)(root:Site n)(p:ℕ):ℝ:=
  ∑i:Fin 4,∑j:Fin 4,∑f:ActualStationaryRectPoint432 p,
    actualOldRectInternalFacePrice432 U root p f i j

theorem actualOldAxialSlidePairFaceBudget432(U:Config n)(root:Site n)(p:ℕ)(o:FrameOrder)
    (i j:Fin 4)(horder:o.symm i<o.symm j):
    (∑q:ActualOldAxialSlideOccurrence432 p o i j,
      chord (plaquetteGroup U
        (actualOldFramePatchSite432 root p
          (actualOldAxialSlideFace432 p o q.val.1.1 q.val.1.2 i j q.val.2)) i j))≤
      (p:ℝ)^5*∑f:ActualStationaryRectPoint432 p,
        actualOldRectInternalFacePrice432 U root p f i j:=by
  classical
  let A:=ActualOldAxialSlideOccurrence432 p o i j
  let face:=fun q:A=>actualOldAxialSlideFace432 p o q.val.1.1 q.val.1.2 i j q.val.2
  have hij:i≠j:=by intro he;subst j;exact (lt_irrefl _) horder
  have hpoint:∀q:A,actualOldRectInternalFacePrice432 U root p (face q) i j=
      chord (plaquetteGroup U (actualOldFramePatchSite432 root p (face q)) i j):=by
    intro q
    obtain ⟨hi,hj⟩:=actualOldAxialSlideFaceInternal432 p o i j horder q
    unfold actualOldRectInternalFacePrice432
    rw [if_pos ⟨hij,hi,hj⟩]
  have hreplace:(∑q:ActualOldAxialSlideOccurrence432 p o i j,
      chord (plaquetteGroup U (actualOldFramePatchSite432 root p (actualOldAxialSlideFace432 p o q.val.1.1 q.val.1.2 i j q.val.2)) i j))=
    ∑q:A,actualOldRectInternalFacePrice432 U root p (face q) i j:=Finset.sum_congr rfl (fun q _=>(hpoint q).symm)
  rw [hreplace]
  have hsum:(∑q:A,actualOldRectInternalFacePrice432 U root p (face q) i j)=
    ∑f:ActualStationaryRectPoint432 p,
      (Fintype.card (ActualOldAxialSlideFaceFiber432 p o i j f):ℝ)*
        actualOldRectInternalFacePrice432 U root p f i j:=by
    calc
      _=∑f:ActualStationaryRectPoint432 p,∑q:A,
        if face q=f then actualOldRectInternalFacePrice432 U root p f i j else 0:=by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro q _
        simp [eq_comm]
      _=_:=by
        apply Finset.sum_congr rfl
        intro f _
        rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
        congr 1
        have ec:ActualOldAxialSlideFaceFiber432 p o i j f≃{q:A//face q=f}:=Equiv.refl _
        have hc: (Finset.univ.filter (fun q:A=>face q=f)).card=Fintype.card (ActualOldAxialSlideFaceFiber432 p o i j f):=
          (Fintype.card_subtype (fun q:A=>face q=f)).symm.trans (Fintype.card_congr ec).symm
        exact_mod_cast hc
  rw [hsum,Finset.mul_sum]
  exact Finset.sum_le_sum (fun f _=>mul_le_mul_of_nonneg_right
    (by exact_mod_cast actualOldAxialSlideFaceFiberCount432 p o i j horder f)
    (by unfold actualOldRectInternalFacePrice432;split;exact Real.sqrt_nonneg _;exact le_rfl))

/-- Exact dependent occurrence reindex: same root, tip stored positive edge,
later axis and actual ordinal. -/
def actualOldAxialSlideBankEquiv432(p:ℕ)(o:FrameOrder):
    (Σ r:ActualStationaryRectPoint432 p,Σ e:ActualOldRectInternalEdgeIndex432 p,
      Σ j:Fin 4,ActualRectAxisOccurrence432 p r e.val.1 j)≃
    (Σ i:Fin 4,Σ j:Fin 4,ActualOldAxialSlideOccurrence432 p o i j) where
  toFun q:=⟨q.2.1.val.2,q.2.2.1,⟨⟨(q.1,q.2.1.val.1),q.2.2.2⟩,q.2.1.property⟩⟩
  invFun q:=⟨q.2.2.val.1.1,⟨(q.2.2.val.1.2,q.1),q.2.2.property⟩,q.2.1,q.2.2.val.2⟩
  left_inv q:=by rcases q with ⟨r,e,j,k⟩;rcases e with ⟨⟨x,i⟩,he⟩;rfl
  right_inv q:=by rcases q with ⟨i,j,q⟩;rcases q with ⟨⟨⟨r,x⟩,k⟩,he⟩;rfl

/-- Sum over every genuine internal tip edge and every actual
root. No extra path multiplicity: each later axis and ordinal
is exactly the occurrence bank above. -/
theorem actualOldAxialSlideAllBudget432(U:Config n)(root:Site n)(p:ℕ)(o:FrameOrder):
    (∑r:ActualStationaryRectPoint432 p,∑e:ActualOldRectInternalEdgeIndex432 p,
      actualOldAxialSlideUpper432 U root p o r e.val.1 e.val.2)≤
      2*(p:ℝ)^5*actualOldRectOrderedFaceSum432 U root p:=by
  classical
  unfold actualOldAxialSlideUpper432 actualOldRectOrderedFaceSum432
  have hsum:(∑r:ActualStationaryRectPoint432 p,∑e:ActualOldRectInternalEdgeIndex432 p,
      2*∑j:Fin 4,if o.symm e.val.2<o.symm j then
        ∑k:ActualRectAxisOccurrence432 p r e.val.1 j,chord (plaquetteGroup U
          (actualOldFramePatchSite432 root p (actualOldAxialSlideFace432 p o r e.val.1 e.val.2 j k))
          e.val.2 j) else 0)=
    2*∑i:Fin 4,∑j:Fin 4,if o.symm i<o.symm j then
      ∑q:ActualOldAxialSlideOccurrence432 p o i j,chord (plaquetteGroup U
        (actualOldFramePatchSite432 root p (actualOldAxialSlideFace432 p o q.val.1.1 q.val.1.2 i j q.val.2))
        i j) else 0:=by
    simp_rw [←Finset.mul_sum]
    congr 1
    let A:=Σ r:ActualStationaryRectPoint432 p,Σ e:ActualOldRectInternalEdgeIndex432 p,
      Σ j:Fin 4,ActualRectAxisOccurrence432 p r e.val.1 j
    let B:=Σ i:Fin 4,Σ j:Fin 4,ActualOldAxialSlideOccurrence432 p o i j
    let F:=fun q:B=>if o.symm q.1<o.symm q.2.1 then chord (plaquetteGroup U
      (actualOldFramePatchSite432 root p (actualOldAxialSlideFace432 p o q.2.2.val.1.1 q.2.2.val.1.2 q.1 q.2.1 q.2.2.val.2)) q.1 q.2.1) else 0
    have he: (∑q:A,F (actualOldAxialSlideBankEquiv432 p o q))=∑q:B,F q:=(actualOldAxialSlideBankEquiv432 p o).sum_comp F
    change (∑q:(Σ r:ActualStationaryRectPoint432 p,Σ e:ActualOldRectInternalEdgeIndex432 p,
      Σ j:Fin 4,ActualRectAxisOccurrence432 p r e.val.1 j),F (actualOldAxialSlideBankEquiv432 p o q))=
      ∑q:(Σ i:Fin 4,Σ j:Fin 4,ActualOldAxialSlideOccurrence432 p o i j),F q at he
    rw [Fintype.sum_sigma,Fintype.sum_sigma] at he
    simp only [Fintype.sum_sigma] at he
    change (∑r:ActualStationaryRectPoint432 p,∑e:ActualOldRectInternalEdgeIndex432 p,∑j:Fin 4,
      ∑k:ActualRectAxisOccurrence432 p r e.val.1 j,if o.symm e.val.2<o.symm j then chord (plaquetteGroup U
        (actualOldFramePatchSite432 root p (actualOldAxialSlideFace432 p o r e.val.1 e.val.2 j k)) e.val.2 j) else 0)=
      ∑i:Fin 4,∑j:Fin 4,∑q:ActualOldAxialSlideOccurrence432 p o i j,
        if o.symm i<o.symm j then chord (plaquetteGroup U
          (actualOldFramePatchSite432 root p (actualOldAxialSlideFace432 p o q.val.1.1 q.val.1.2 i j q.val.2)) i j) else 0 at he
    simpa only [Finset.sum_ite_irrel,Finset.sum_const_zero] using he
  rw [hsum,show 2*(p:ℝ)^5*(∑i:Fin 4,∑j:Fin 4,∑f:ActualStationaryRectPoint432 p,
    actualOldRectInternalFacePrice432 U root p f i j)=
    2*((p:ℝ)^5*(∑i:Fin 4,∑j:Fin 4,∑f:ActualStationaryRectPoint432 p,
    actualOldRectInternalFacePrice432 U root p f i j)) by ring]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  split
  · exact actualOldAxialSlidePairFaceBudget432 U root p o i j (by assumption)
  · apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg (fun f _=>by unfold actualOldRectInternalFacePrice432;split;exact Real.sqrt_nonneg _;exact le_rfl)

/-- Choose one true axial root in the lifted rectangle,
with fixed actual coordinate order. Each internal physical
edge counted once; cost O(p)*ordered physical face sum. -/
theorem actualOldAxialGoodRoot432(U:Config n)(root:Site n)(p:ℕ)(hp:0<p)(o:FrameOrder):
    ∃r:ActualStationaryRectPoint432 p,
      (∑e:ActualOldRectInternalEdgeIndex432 p,
        chord (actualOldAxialFrame432 U root p o r e.val.1*
          U (actualOldFramePatchSite432 root p e.val.1,e.val.2)*
          (actualOldAxialFrame432 U root p o r (actualOldRectInternalEdgeEnd432 p e))⁻¹))≤
        2*(p:ℝ)*actualOldRectOrderedFaceSum432 U root p:=by
  classical
  haveI:Nonempty (ActualStationaryRectPoint432 p):=⟨fun _=>⟨0,hp⟩⟩
  let C:=actualOldRectOrderedFaceSum432 U root p
  let cost:=fun r:ActualStationaryRectPoint432 p=>∑e:ActualOldRectInternalEdgeIndex432 p,
    chord (actualOldAxialFrame432 U root p o r e.val.1*
      U (actualOldFramePatchSite432 root p e.val.1,e.val.2)*
      (actualOldAxialFrame432 U root p o r (actualOldRectInternalEdgeEnd432 p e))⁻¹)
  have htotal:∑r,cost r≤2*(p:ℝ)^5*C:=
    (Finset.sum_le_sum (fun r _=>Finset.sum_le_sum (fun e _=>
      actualOldAxialFrameEdgeSlideChord432 U root p o r e))).trans
        (actualOldAxialSlideAllBudget432 U root p o)
  by_contra! h
  have hs:∑r:ActualStationaryRectPoint432 p,2*(p:ℝ)*C<∑r,cost r:=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun r _=>h r)
  have he:∑r:ActualStationaryRectPoint432 p,2*(p:ℝ)*C=2*(p:ℝ)^5*C:=by
    simp [ActualStationaryRectPoint432,Fintype.card_fun,nsmul_eq_mul] <;> ring
  rw [he] at hs
  exact (not_lt_of_ge htotal) hs

end Step17Source.Occupied.Marked


#print axioms Step17Source.Occupied.Marked.actualOldAxialGoodRoot432
