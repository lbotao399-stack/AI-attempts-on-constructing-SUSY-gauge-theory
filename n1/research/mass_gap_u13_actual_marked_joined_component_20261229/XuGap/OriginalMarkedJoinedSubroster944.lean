import XuGap.OriginalMarkedJoinedGaussianIntegral944

/-! In original first gas only USED coordinates are needed. Any
injective subroster or reindex of the literal selected windows is
another view of precisely the same columns, active set and rows.
The covariance is the principal submatrix, and mean the restriction.
This enables an arbitrary finite number of joined components by
iterating the two-component factor on actual restrictions. -/
noncomputable section
namespace XuGap.MagneticGrid
open Matrix Finset
open XuGap.Sprint19
variable {I I' G R V C Label:Type} [DecidableEq G]

def originalJoinedSubwindows944 (w:Windows I G) (e:I'↪I):Windows I' G where
  loc:=e.trans w.loc
  active:=w.active
  patch i:=w.patch (e i)
  center i:=w.center (e i)
  live i:=w.live (e i)

variable [Fintype R]

theorem originalJoinedSubEntry944 (w:Windows I G) (e:I'↪I) (A:Rows G R)
    (i:I') (x:G): (originalJoinedSubwindows944 w e).entry A i x=w.entry A (e i) x:=rfl

theorem originalJoinedSubMean944 (w:Windows I G) (e:I'↪I) (A:Rows G R)
    (i:I'): (originalJoinedSubwindows944 w e).mean A i=w.mean A (e i):=rfl

theorem originalJoinedSubCov944 (w:Windows I G) (e:I'↪I) (A:Rows G R):
    (originalJoinedSubwindows944 w e).cov A=(w.cov A).submatrix e e:=by
  ext i j
  rfl

variable [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']

theorem originalJoinedSubPositive944 (w:Windows I G) (e:I'↪I) (A:Rows G R)
    (hC:(w.cov A).PosDef):
    ((originalJoinedSubwindows944 w e).cov A).PosDef:=by
  rw [originalJoinedSubCov944]
  exact originalSelectedCovariancePD944 _ hC e

variable [Fintype V] [DecidableEq C]

/-- Retained support queries, including all owners, are unchanged.
The original graph is not recomputed after omitting unused Z reads. -/
def originalJoinedSubSupport944 (w:Windows I G) (e:I'↪I)
    (a:V→OriginalJoinedFactor944 G Label) (p:V→C)
    (hp:∀ v u,p v=p u ↔
      (mixedPackingGraph944 (fun v=>(a v).complete)).Reachable v u)
    (owner:I→V) (hW:∀ i,w.patch i⊆(a (owner i)).numerical):
    OriginalJoinedWindowSupport944 (originalJoinedSubwindows944 w e) C:=
  originalJoinedMarkedWindow944 _ a p hp (owner∘e) (fun i=>hW (e i))

#print axioms originalJoinedSubEntry944
#print axioms originalJoinedSubMean944
#print axioms originalJoinedSubCov944
#print axioms originalJoinedSubPositive944
#print axioms originalJoinedSubSupport944
end XuGap.MagneticGrid
