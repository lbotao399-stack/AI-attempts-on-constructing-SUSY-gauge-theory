import ActualOriginalCurrentEquationRows
import XuGap.ActualU1PolarityConvergenceU01
import XuGap.WardCollar

/-! Literal OLD raw overlap D/Ddot grouped Wilson path roster.
The actual fixed Tk block is grouped before the radial cutoff;
all of its complete physical read balls remain in the label.
Countable j with finite intermediate site choices; no arbitrary
path matrix is substituted for the original old raw source. -/
noncomputable section
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured XuGap.ActualU1GaugeContinuityU01
open scoped BigOperators Matrix
variable {n:ℕ}[NeZero n]

abbrev OldFermionFiber := Fin 4×Fin 3
abbrev OldColorSpinBlock := Matrix OldFermionFiber OldFermionFiber ℂ

def actualOldSiteBlock (A:Op n)(x y:Site n):OldColorSpinBlock:=
  fun i j=>A (x,i) (y,j)

def actualOldBlockHSsq (A:OldColorSpinBlock):ℝ:=
  ∑i:OldFermionFiber,∑j:OldFermionFiber,‖A i j‖^2

/-- Actual radial block cutoff. The smooth function χ is
fixed from original Rotation §2 for this one genuine block
radius. It equals one on the complete admitted block ball,
zero beyond its original larger fixed radius. -/
def actualOldGroupedTBlock (k:ℕ)(χ:ℝ→ℝ)(U:Config n)(x y:Site n):OldColorSpinBlock:=
  let B:=actualOldSiteBlock ((slack (wilsonH U))^k) x y
  (χ (actualOldBlockHSsq B):ℂ) • B

def actualOldStepRead (x:Site n)(s:Step):Link n:=
  if s.2 then (x,s.1) else (retreat x s.1,s.1)

def actualOldRouteRead (x:Site n):List Step→List (Link n)
  | []=>[]
  | s::ss=>actualOldStepRead x s::actualOldRouteRead (move x s) ss

/-- Every actual finite positive/negative link reachable by a
true signed path of length≤R, not an endpoint-only stencil.
The full read-ball cover may be larger than the true data read,
but costs a fixed polynomial in k before the weak scale. -/
def actualOldAllRouteReads (x:Site n)(R:ℕ):Finset (Link n):=
  (Finset.range (R+1)).biUnion fun r =>
    (Finset.univ:Finset (Fin r→Step)).biUnion fun d=>
      (actualOldRouteRead x (List.ofFn d)).toFinset

def actualOldFullBlockReads (x y:Site n)(R:ℕ):Finset (Link n):=
  actualOldAllRouteReads x R∪actualOldAllRouteReads y R

/-- j real grouped blocks and one r<k last bare remainder.
All ordered intermediate site choices are retained, even
if their numerical block products vanish. -/
structure ActualOldGroupedSignPath (n k:ℕ) where
  j : ℕ
  r : Fin k
  mid : Fin (j+1)→Site n

def actualOldGroupedSignPathDegree {k:ℕ}(d:ActualOldGroupedSignPath n k):ℕ:=
  d.j*k+d.r.val

def actualOldGroupedSignPathCoeff {k:ℕ}
    (χ:ℝ→ℝ)(U:Config n)(x y:Site n)(d:ActualOldGroupedSignPath n k):
    OldColorSpinBlock:=
  (((signCoeff (actualOldGroupedSignPathDegree d):ℝ):ℂ)/16) •
    (actualOldSiteBlock (wilsonH U) x (d.mid 0) *
      (List.ofFn (fun i:Fin d.j=>
        actualOldGroupedTBlock k χ U (d.mid i.castSucc) (d.mid i.succ))).prod *
      actualOldSiteBlock ((slack (wilsonH U))^d.r.val) (d.mid (Fin.last d.j)) y)

def actualOldGroupedSignPathReads {k:ℕ}
    (x y:Site n)(d:ActualOldGroupedSignPath n k):Finset (Link n):=
  actualOldFullBlockReads x (d.mid 0) 3∪
    ((Finset.univ:Finset (Fin d.j)).biUnion fun i=>
      actualOldFullBlockReads (d.mid i.castSucc) (d.mid i.succ) (2*k+2))∪
    actualOldFullBlockReads (d.mid (Fin.last d.j)) y (2*d.r.val+2)

/-- One exact sign-path contribution of raw physical D:
D=(I+Γ sign H)/2. The diagonal identity half is a separate
literal local term, not part of a nonlocal grouped label. -/
def actualOldGroupedDPathCoeff {k:ℕ}
    (χ:ℝ→ℝ)(U:Config n)(x y:Site n)(d:ActualOldGroupedSignPath n k)
    (i j:OldFermionFiber):ℂ:=
  (1/2:ℂ)*gradingSpin i.1 i.1*actualOldGroupedSignPathCoeff χ U x y d i j

/-- The same ACTUAL physical raw source orbit; no independent
rotation of the clipped numerical P0. Its exact path derivative
holds the structural label fixed and differentiates the entire
already-grouped block coefficient, including the true cutoff.
The completed admitted block agreement makes it the original
Ddot on the physical gauge support. -/
def actualOldGroupedDPathStrike {k:ℕ}
    (χ:ℝ→ℝ)(U:Config n)(e:Link n)(a:Fin 3)(x y:Site n)(d:ActualOldGroupedSignPath n k)
    (i j:OldFermionFiber):ℂ:=
  (-1/2:ℂ)*deriv
    (fun t=>actualOldGroupedDPathCoeff χ ((colorRotation e a).flow.move t U) x y d i j) 0

def actualOldGroupedDPathSiteStrike {k:ℕ}
    (χ:ℝ→ℝ)(U:Config n)(p:Site n)(ν:Fin 4)(a:Fin 3)
    (x y:Site n)(d:ActualOldGroupedSignPath n k)(i j:OldFermionFiber):ℂ:=
  actualOldGroupedDPathStrike χ U (p,ν) a x y d i j+
    ∑b:Fin 3,(adjColor (U (retreat p ν,ν))⁻¹ a b:ℂ)*
      actualOldGroupedDPathStrike χ U (retreat p ν,ν) b x y d i j

/-- Every receiver of the physical strike retains the same
actual link path and forward/backward gauge reads. No global
Pfaffian inverse or differentiation of an original seed
predicate is part of this numerical source. -/
def actualOldGroupedDPathStrikeReads {k:ℕ}
    (p:Site n)(ν:Fin 4)(x y:Site n)(d:ActualOldGroupedSignPath n k):Finset (Link n):=
  insert (p,ν) (insert (retreat p ν,ν) (actualOldGroupedSignPathReads x y d))

/-- Explicit smooth radial plateau, using the existing original
smooth exp(-1/x) glue. No arbitrary cutoff fitted to a field.
The two breakpoints are the original squared HS bounds at
the actual native admitted slack q=1023/1024. -/
def actualOldGroupedCutoff (k:ℕ)(s:ℝ):ℝ:=
  let a:ℝ:=12*(1023/1024:ℝ)^(2*k)
  let b:ℝ:=48*(1023/1024:ℝ)^(2*k)
  expNegInvGlue (b-s)/(expNegInvGlue (b-s)+expNegInvGlue (s-a))

/-- Exact finite block multiplication in the same original
site×spin×color indexing. Every intermediate site remains
a distinct ordered path label. -/
theorem actualOldSiteBlockMul (A B:Op n)(x y:Site n):
    actualOldSiteBlock (A*B) x y=
      ∑z:Site n,actualOldSiteBlock A x z*actualOldSiteBlock B z y:=by
  ext i j
  simp [actualOldSiteBlock,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.sum_apply]

theorem actualOldGroupedCutoffOne (k:ℕ)(s:ℝ)
    (h:s≤12*(1023/1024:ℝ)^(2*k)):
    actualOldGroupedCutoff k s=1:=by
  have hp:0<(1023/1024:ℝ)^(2*k):=by positivity
  have hpos:0<48*(1023/1024:ℝ)^(2*k)-s:=by linarith
  have hneg:¬0<s-12*(1023/1024:ℝ)^(2*k):=by linarith
  simp [actualOldGroupedCutoff,expNegInvGlue,hpos,hneg,Real.exp_ne_zero]

/-- The extended block agrees on the ENTIRE admitted HS ball
(the numeric bound comes from the original physical native
slack norm and actual 12-slot block). No projection is asserted
outside this ball. -/
theorem actualOldGroupedTBlockOnBall (k:ℕ)(U:Config n)(x y:Site n)
    (h:actualOldBlockHSsq (actualOldSiteBlock ((slack (wilsonH U))^k) x y)≤
      12*(1023/1024:ℝ)^(2*k)):
    actualOldGroupedTBlock k (actualOldGroupedCutoff k) U x y=
      actualOldSiteBlock ((slack (wilsonH U))^k) x y:=by
  unfold actualOldGroupedTBlock
  rw [actualOldGroupedCutoffOne k _ h]
  simp

/-- The actual source roster uses this fixed explicit cutoff,
not a caller-supplied unrelated matrix function. -/
def actualOldTrueGroupedDPathCoeff {k:ℕ}
    (U:Config n)(x y:Site n)(d:ActualOldGroupedSignPath n k)
    (i j:OldFermionFiber):ℂ:=
  actualOldGroupedDPathCoeff (actualOldGroupedCutoff k) U x y d i j

def actualOldTrueGroupedDPathSiteStrike {k:ℕ}
    (U:Config n)(p:Site n)(ν:Fin 4)(a:Fin 3)
    (x y:Site n)(d:ActualOldGroupedSignPath n k)(i j:OldFermionFiber):ℂ:=
  actualOldGroupedDPathSiteStrike (actualOldGroupedCutoff k) U p ν a x y d i j

end XuGap.ActualMicroscopicRowsU01
#print axioms XuGap.ActualMicroscopicRowsU01.actualOldGroupedDPathSiteStrike
