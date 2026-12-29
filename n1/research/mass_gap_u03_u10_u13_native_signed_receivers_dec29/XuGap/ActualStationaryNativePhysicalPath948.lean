import XuGap.ActualStationaryNativePhysicalStep948
import XuGap.ActualNativePhysicalSignPath
import XuGap.ActualStationaryPathQueryRead948

/-! Literal original physical forward-link query roster for every
native reflected signed path, including reversal. The true original
color transport depends exactly on these link reads. Averaged
coordinate orders keep the individual path labels; comparison
terms retain both concatenated paths AND the direct path. -/
noncomputable section
namespace XuGap.ActualStationaryNativePhysicalPath948
open scoped BigOperators Matrix
open XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Config Site)
open XuGap.ActualMagneticSignedPaths (Step stepVector)
open XuGap.ActualNativeTorusWeight (torusShift indexLength_add_le)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativeAxisOrder
open XuGap.ActualNativeOrderAverage
open XuGap.ActualNativeOrderedTransport
open XuGap.ActualStationaryNativePhysicalStep948

variable {n:ℕ} [NeZero n]
open XuGap.ActualStationaryPathQueryRead948

def pathQueries : FlatSite n→List Step→List (Query n):=
  pathQuery (fun x s=>torusShift n x (stepVector s)) forwardQuery

theorem pathQueries_length (x:FlatSite n) (l:List Step):(pathQueries x l).length=l.length:=
  path_query_length _ _ x l

omit [NeZero n] in
theorem matrixGridPath_query_product (UU : XuGap.ActualNativeTorusWeight.Site n → XuGap.ActualMagneticSignedPaths.Step → XuGap.ActualNativePhysicalSignPath.ColorMat) (x:FlatSite n) (l:List Step):
    matrixGridPath n UU x l=pathProduct (fun x s=>torusShift n x (stepVector s)) UU x l:=by
  induction l generalizing x with
  | nil=>rfl
  | cons s l ih=>
    rw [matrixGridPath,pathProduct,ih]

theorem actual_path_query_eq (A B:Config n) (x:FlatSite n) (l:List Step)
    (h:∀ q∈pathQueries x l,A q=B q):
    matrixGridPath n (nativeU A) x l=matrixGridPath n (nativeU B) x l:=by
  rw [matrixGridPath_query_product,matrixGridPath_query_product]
  exact path_product_eq (fun x s=>torusShift n x (stepVector s)) forwardQuery A B
    (nativeU A) (nativeU B) (native_query_eq A B) x l h

end XuGap.ActualStationaryNativePhysicalPath948
end
#print axioms XuGap.ActualStationaryNativePhysicalPath948.matrixGridPath_query_product
#print axioms XuGap.ActualStationaryNativePhysicalPath948.actual_path_query_eq
#print axioms XuGap.ActualStationaryNativePhysicalPath948.pathQueries_length
