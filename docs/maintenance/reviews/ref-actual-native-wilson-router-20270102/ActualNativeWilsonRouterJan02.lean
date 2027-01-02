import YM.CF.Scree.Brief
import YM.CF.Tulip.Metro
import YM.CF.Operator.Series

/-! Literal native hard-two changed-link matrix and grouped Wilson sign path
source for the smooth top. Uncompiled source candidate; the exact complete
native connected Force/ribbon compiler remains to connect. -/
noncomputable section
namespace YM.CF.Py.Rate
open YM YM.Lattice YM.CF YM.CF.Tulip YM.CF.Cube YM.CF.Lat YM.CF.Skye YM.CF.Scree
open YM.CF.SU YM.CF.Fock Matrix Finset
open scoped BigOperators Matrix.Norms.L2Operator Classical
attribute [local instance] YM.CF.opCStarAlgebra

variable {n : Side}

/-- Actual physical positive storage edge of the first/second hard child,
from the original odd raw node. -/
def smoothChildEdgeJan02 (x : Site n) (i : Axis) (b : Bool) : reach n :=
  ((if b then node x else node x+step i),i)

/-- Exact symmetric two-child telescoping split in the native matter basis:
(A1-B1)(A2+B2)/2 and (A1+B1)(A2-B2)/2. This is per-child
covariant under reversing the oriented hard path. -/
def smoothChildDifferenceJan02 (U V : Pane n) (x : Site n) (i : Axis)
    (b : Bool) : Op Slot :=
  let e₁ := smoothChildEdgeJan02 x i true
  let e₂ := smoothChildEdgeJan02 x i false
  let A₁ := (matter (U e₁)).val
  let A₂ := (matter (U e₂)).val
  let B₁ := (matter (V e₁)).val
  let B₂ := (matter (V e₂)).val
  if b then (1/2:ℝ) • ((A₁-B₁)*(A₂+B₂)) else (1/2:ℝ) • ((A₁+B₁)*(A₂-B₂))

/-- Literal native forward hopping defect of one physical raw edge. Negative
hopping is its adjoint, not a second independent child source. -/
def smoothTrackDefectJan02 (U V : Pane n) (e : reach n) (i : Axis) :
    Op (Single n) :=
  ∑ x : Site n, ∑ a : SpinIdx, ∑ b : Bool,
    if smoothChildEdgeJan02 x i b=e then
      panel (x,a) (x+step i,a) ((seam (anticut n) x i) • smoothChildDifferenceJan02 U V x i b)
    else 0

def smoothWilsonDefectJan02 (U V : Pane n) (e : reach n) : Op (Single n) :=
  rock grading (profile U) *
    ∑ i : Axis,
      (-(1/2:ℝ)) • (smoothTrackDefectJan02 U V e i + star (smoothTrackDefectJan02 U V e i))
      + rock (gammaOp i) (profile U) * ((1/2:ℝ) •
         (smoothTrackDefectJan02 U V e i - star (smoothTrackDefectJan02 U V e i)))

/-- Full internal block, never cap individual spin/color entries. -/
abbrev SmoothInternal := SpinIdx × Slot
def smoothNativeBlockJan02 (A : Op (Single n)) (x y : Site n) :
    Matrix SmoothInternal SmoothInternal ℂ :=
  Matrix.of fun a b => A ((x,a.1),a.2) ((y,b.1),b.2)

def smoothNativeBlockHS2Jan02 (A : Op (Single n)) (x y : Site n) : ℝ :=
  ∑ a : SmoothInternal, ∑ b : SmoothInternal,
    Complex.normSq (smoothNativeBlockJan02 A x y a b)

/-- Smooth radial saturation: identity inside unit radius squared, interpolate
to inverse square root across [1,2], uniformly bounded output. -/
def smoothBlockScaleJan02 (r : ℝ) : ℝ :=
  if r ≤ 1 then 1 else
    (1-Real.smoothTransition (r-1)) +
      Real.smoothTransition (r-1) / Real.sqrt r

def smoothCappedBlockMatrixJan02 (a : ℝ) (A : Op (Single n)) : Op (Single n) :=
  Matrix.of fun p q =>
    (smoothBlockScaleJan02 (smoothNativeBlockHS2Jan02 A p.1.1 q.1.1 / a^2) : ℂ) * A p q

theorem smoothCappedBlockIdentityJan02 (a : ℝ) (A : Op (Single n))
    (h : ∀ x y, smoothNativeBlockHS2Jan02 A x y / a^2 ≤ 1) :
    smoothCappedBlockMatrixJan02 a A = A := by
  ext p q
  simp [smoothCappedBlockMatrixJan02,smoothBlockScaleJan02,h]

/-- Actual native Series.slack, grouped in one fixed q block before absolute
values. Short remainder remains its exact original ordered factor. -/
def smoothGroupedSlackJan02 (q : ℕ) (a : ℝ) (H : Op (Single n)) :
    Op (Single n) := smoothCappedBlockMatrixJan02 a ((slack H)^q)

def smoothEndpointPowerJan02 (q : ℕ) (a : ℝ) (H : Op (Single n)) (k : ℕ) :
    Op (Single n) := (smoothGroupedSlackJan02 q a H)^(k/q) * (slack H)^(k%q)

/-- Exactly one original physical inserted D_e, in the bilateral native
ordered power identity. Native SignScalar.c is the actual binomial weight. -/
def smoothProjectorLeafJan02 (q : ℕ) (a : ℝ) (H Hstar D : Op (Single n))
    (k : ℕ) : Op (Single n) :=
  (SignScalar.c k / 32 : ℝ) •
    (D * smoothEndpointPowerJan02 q a Hstar k -
      (1/256:ℝ) • (H * ∑ j ∈ Finset.range k,
        smoothEndpointPowerJan02 q a H j * (H*D+D*Hstar) *
          smoothEndpointPowerJan02 q a Hstar (k-1-j)))

def smoothNativePairingJan02 (n : Side) : Op (Single n) :=
  Dial.spotC (fun _ : Site n => basisKet (default : Aux))

def smoothNativeRawQuadraticJan02 (q : ℕ) (a : ℝ) (U V : Pane n)
    (e : reach n) : Op (Single n) :=
  smoothNativePairingJan02 n *
    (∑' k : ℕ, smoothProjectorLeafJan02 q a
      (dome n (profile U)) (dome n (profile V)) (smoothWilsonDefectJan02 U V e) k)

/-- Ordered numerator path, including its final short block (even if that
short block has length zero). Every integer block/pivot index retained. -/
def smoothEndpointPathCoefficientJan02 (q : ℕ) (a : ℝ) (H : Op (Single n))
    (k : ℕ) (p : Fin (k/q+2) → Single n) : ℂ :=
  ∏ j : Fin (k/q+1),
    (if j.val < k/q then smoothGroupedSlackJan02 q a H
       else (slack H)^(k%q)) (p j.castSucc) (p j.succ)

/-- Actual ordered native physical raw pivots, not a numerical support.
The additional original owner seed and changed-link reads are inserted by
the complete native raw branch compiler. -/
def smoothEndpointPivotsJan02 (k q : ℕ) (p : Fin (k/q+2) → Single n) :
    List (Seat n) := List.ofFn fun i => node (p i).1.1

def smoothPathCentersJan02 (stride : ℕ) (p : List (Seat n)) : Support (More n) :=
  (p.zipIdx.filter fun z => z.2 % max 1 stride=0).map Prod.fst |>.toFinset
    ∪ p.getLast?.toList.toFinset

def smoothBranchBoxSupportJan02 (B C stride : ℕ) (D : Support (More n))
    (paths : List (List (Seat n))) : Support (More n) :=
  Lattice.halo (C*B) (D ∪ (paths.map (smoothPathCentersJan02 stride)).foldr (·∪·) ∅)

end YM.CF.Py.Rate
end
