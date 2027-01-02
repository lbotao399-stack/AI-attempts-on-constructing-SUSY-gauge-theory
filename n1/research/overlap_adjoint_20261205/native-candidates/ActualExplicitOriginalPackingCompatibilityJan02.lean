import ActualExplicitPriorFullRawFromGeometryJan02
import ActualOldRegisteredOrdinaryInputCore432
import ActualU03KIncidenceQSuppression948

/-! Actual original §11.1-11.2 packing data at the settled old grid:
K original supports (not enlarged dependency supports), assigned
fine flags, actual selected fine nondefault faces and q suppression.
All cross-component tests use the actual original centered parent.
Source-only candidate. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualOrdinaryProjectedComponentWindow851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualSixPhysicalRows851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}{K Γ:Type}[DecidableEq K]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

structure ActualExplicitOriginalPackingJan02 (N:ℕ+)(K:Type) [NeZero N.val] where
  original:K→Finset (Site N.val)
  flags:K→Finset (Site N.val)
  flagsSub:∀k,flags k⊆original k
  flagsNonempty:∀k,(flags k).Nonempty

variable (P:ActualExplicitOriginalPackingJan02 N K)
variable (Ks:Finset K)(Sf:Finset (RegisteredFace N.val))

/-- Literal original registered physical face incidence, exact
same ordered positive axes as registeredOrdinaryInput. -/
def actualExplicitRegisteredFineFaceSitesJan02(p:RegisteredFace N.val):Finset (Site N.val):=
  {p.1,advance p.1 (orderedFaceAxis p.2 0),
    advance p.1 (orderedFaceAxis p.2 1),
    advance (advance p.1 (orderedFaceAxis p.2 0)) (orderedFaceAxis p.2 1)}

/-- Same four-vertex geometry used by literal generated physical fine seed sites. -/
theorem actualExplicitRegisteredFaceProjectedJan02 (L:ℕ)
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)
    (U Ubar:Config N.val)(V:Config M.val)(Q:RegisteredBond M.val→SU2)(cut:ℕ)
    (p:RegisteredFace N.val):
    (actualExplicitRegisteredFineFaceSitesJan02 p).image (nativeCenteredParent (m:=M.val) L)=
      physicalFineIncident (registeredOrdinaryInput S step row v U Ubar V Q cut) L p:=by
  simp [actualExplicitRegisteredFineFaceSitesJan02,physicalFineIncident,registeredOrdinaryInput]

def actualExplicitOriginalCoveredJan02(x:Site N.val):Bool:=by
  classical
  exact decide (∃k∈Ks,x∈P.original k)

def actualExplicitOriginalKCompatibleJan02:Prop:=
  (∀k∈Ks,∀l∈Ks,k≠l→Disjoint (P.original k) (P.original l)) ∧
  (∀k∈Ks,∀x∈P.flags k,∃p∈Sf,x∈actualExplicitRegisteredFineFaceSitesJan02 p)

/-- The actual selected owner profile q at this physical fine
site is eligible iff no chosen original K support covers it.
The decision uses original support not the enlarged graph halo. -/
theorem actualExplicitOriginalCoveredFalseJan02(x:Site N.val):
    actualExplicitOriginalCoveredJan02 P Ks x=false↔∀k∈Ks,x∉P.original k:=by
  classical
  simp [actualExplicitOriginalCoveredJan02]

variable (L:ℕ)(kc:K→Γ)(fc:RegisteredFace N.val→Γ)
variable (support:Γ→Finset (NativeSite M.val))
variable (hsep:∀c d,c≠d→Disjoint (support c) (support d))
variable (hK:∀k∈Ks,∀x∈P.original k,nativeCenteredParent (m:=M.val) L x∈support (kc k))
variable (hF:∀p∈Sf,∀x∈actualExplicitRegisteredFineFaceSitesJan02 p,
  nativeCenteredParent (m:=M.val) L x∈support (fc p))
local notation "parent"=>nativeCenteredParent (m:=M.val) L

/-- Actual fine face meeting an original K-assigned flag cannot
lie in a different true graph component. -/
theorem actualExplicitKFineIncidenceSameComponentJan02(k:K)(hk:k∈Ks)
    (p:RegisteredFace N.val)(hp:p∈Sf)(x:Site N.val)(hx:x∈P.flags k)
    (hf:x∈actualExplicitRegisteredFineFaceSitesJan02 p):kc k=fc p:=by
  by_contra hn
  exact Finset.disjoint_left.mp (hsep _ _ hn)
    (hK k hk x (P.flagsSub k hx)) (hF p hp x hf)

/-- The original packing conflict/assigned flag incidence is
exactly its fixed true-component restriction. No outside
completion of K or fine face labels is counted as a local term. -/
theorem actualExplicitKCompatibleFiberIffJan02:
    actualExplicitOriginalKCompatibleJan02 P Ks Sf↔
    ∀c,
      (∀k∈Ks,∀l∈Ks,kc k=c→kc l=c→k≠l→
        Disjoint (P.original k) (P.original l)) ∧
      (∀k∈Ks,kc k=c→∀x∈P.flags k,
        ∃p∈Sf,fc p=c∧x∈actualExplicitRegisteredFineFaceSitesJan02 p):=by
  constructor
  · rintro ⟨hpack,hflags⟩ c
    refine ⟨fun k hk l hl _ _ hn=>hpack k hk l hl hn,?_⟩
    intro k hk hkc x hx
    obtain ⟨p,hp,hx'⟩:=hflags k hk x hx
    exact ⟨p,hp,(actualExplicitKFineIncidenceSameComponentJan02 P Ks Sf L kc fc support hsep hK hF k hk p hp x hx hx').symm.trans hkc,hx'⟩
  · intro h
    refine ⟨?_,?_⟩
    · intro k hk l hl hn
      by_cases hc:kc k=kc l
      · exact (h (kc k)).1 k hk l hl rfl hc.symm hn
      · rw [Finset.disjoint_left]
        intro x hx hy
        exact Finset.disjoint_left.mp (hsep _ _ hc) (hK k hk x hx) (hK l hl x hy)
    · intro k hk x hx
      obtain ⟨p,hp,_,hf⟩:=(h (kc k)).2 k hk rfl x hx
      exact ⟨p,hp,hf⟩

/-- Same global covered value for a genuine q-site query in
a true component, with only K labels in THAT component. Both
positive and negative answers are retained by actual query support. -/
theorem actualExplicitCoveredFiberJan02(c:Γ)(x:Site N.val)
    (hread:parent x∈support c):
    (∃k∈Ks,x∈P.original k)↔∃k∈Ks,kc k=c∧x∈P.original k:=by
  constructor
  · rintro ⟨k,hk,hx⟩
    have hc:kc k=c:=by
      by_contra hn
      exact Finset.disjoint_left.mp (hsep _ _ hn) (hK k hk x hx) hread
    exact ⟨k,hk,hc,hx⟩
  · rintro ⟨k,hk,_,hx⟩
    exact ⟨k,hk,hx⟩

end
end Step17Source.Occupied.Marked
