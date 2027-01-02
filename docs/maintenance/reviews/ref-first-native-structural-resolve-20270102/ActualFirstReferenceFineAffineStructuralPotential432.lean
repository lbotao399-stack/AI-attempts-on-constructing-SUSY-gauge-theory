import ActualPhysicalRowMatrixRegistration432
import ActualFirstSignedPhysicalStoredRead432
import ActualOldNativeDirectFaceReadCore432

/-! Reconstruct the missing exact structural potential alias from
the literal retained canonical coefficient sum and original dF
four-link route. Coefficient transport uses fixed copied fields;
its complete held read remains separate from moving dF potential.
Source candidate. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators
noncomputable section

variable {n:ℕ}[NeZero n]
/-- Every possible retained ell target regardless of coefficient
zero, including repeated periodic physical endpoints. -/
def actualFirstKeptEllEndpoints432 (R:ℕ)(p:RegisteredFace n):Finset (RegisteredFace n):=by
  classical
  exact Finset.univ.filter fun q=>∃d:Fin 4→Fin (2*R+1),
    (canonicalRoute (boundedLiftVector R d)).length≤R ∧
    endSigned p.1 (canonicalRoute (boundedLiftVector R d))=q.1

theorem actualFirstKeptEllOutside432
    (F:FlatSymbol HistTwo HistTwo)(U:Config n)(R:ℕ)(p q:RegisteredFace n)(a b:Fin 3)
    (h:q∉actualFirstKeptEllEndpoints432 R p):
    actualCanonicalGaugeCoefficient F U R p.1 q.1 p.2 q.2 a b=0:=by
  classical
  unfold actualCanonicalGaugeCoefficient
  apply Finset.sum_eq_zero
  intro d hd
  have hn:¬((canonicalRoute (boundedLiftVector R d)).length≤R ∧
      endSigned p.1 (canonicalRoute (boundedLiftVector R d))=q.1):=by
    intro he
    exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,d,he⟩)
  exact if_neg hn

/-- Full structural moving fine curvature rows: direct original
face plus every possible retained transported curvature target.
Transport coefficients themselves are frozen in the affine rows,
and their original full path query belongs to held reads. -/
def actualFirstReferenceFineNativePotential432 (R:ℕ)(p:RegisteredFace n):Finset (Link n):=by
  classical
  exact (insert p (actualFirstKeptEllEndpoints432 R p)).biUnion fun q=>
    (routeStoredLinks q.1 (nativeSelectedFaceRoute
      (orderedFaceAxis q.2 0) (orderedFaceAxis q.2 1))).toFinset

variable (N:ℕ+)
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
def actualFirstReferenceFinePhysicalPotential432 (cutF:Paper.Lattice(N*2))
    (R:ℕ)(p:RegisteredFace(N*2).val):Finset(FineLink N):=by
  classical
  exact (actualFirstReferenceFineNativePotential432 R p).image
    (fun e=>(siteEquiv (N*2) cutF e.1,e.2))

/-- Physical stored signed read map, including negative predecessor;
no numerical or coefficient-dependent support pruning. -/
def actualFirstSignedFineParentPotential432 (cutF:Paper.Lattice(N*2))
    (center:Paper.Lattice N)(R:ℕ)(h:ActualFirstSignedChannel432)
    (p:RegisteredFace(N*2).val):Finset(FineLink N):=by
  classical
  exact (actualFirstReferenceFinePhysicalPotential432 N cutF R p).image
    (actualFirstSignedFineStoredAt432 N h center)

end
end Step17Source.Occupied.HardTwo
