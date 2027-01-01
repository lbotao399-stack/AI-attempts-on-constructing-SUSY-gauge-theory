import ActualCompoundAffineMaskAndAnnular432
import OriginalActualSelectedGramWindowBinding851
import OriginalActualSelectedWindowMean851

/-! Exact first mixed-grid selected affine Rows/Windows constructor.
The full numeric carrier is every true fine link/color, with inactive
identity completion. Actual midpoint distance in doubled physical
coordinates, NOT a cell/start-site distance. Actual row selection is
at whole fine/noise parent, before evaluating numeric derivatives. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.Sprint19 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
open scoped BigOperators
variable (N M : ℕ+) (L : ℕ)
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed : Type} [Fintype Seed]

abbrev FineCol := FineLink N × Fin 3

/-- Physical midpoint numerator at doubled fine lattice: modular
period 4N, coordinate 2*x+1 for the link direction and 2*x otherwise. -/
def fineMidpoint (e : FineLink N) : NativeSite ((N*2)*2).val :=
  fun μ => (2*(e.1 μ).val+(if μ=e.2 then 1 else 0):ℕ)

def actualFineMidWindow (radius:ℕ) (e:FineLink N) : Finset (FineCol N) := by
  classical exact Finset.univ.filter fun q=>
    nativeSupDist (fineMidpoint N e) (fineMidpoint N q.1)≤radius

def compoundActiveCols (sites:Seed→Finset (NativeSite M.val))
    (cutN:Paper.Lattice N) (r:ℝ) (tree:FineLink N→Bool) : Finset (FineCol N) := by
  classical exact Finset.univ.filter fun q=>
    actualCompoundActiveLink N M L sites cutN r tree q.1=true

abbrev ActiveCol (sites:Seed→Finset (NativeSite M.val))
    (cutN:Paper.Lattice N) (r:ℝ) (tree:FineLink N→Bool) :=
  {q:FineCol N // q ∈ compoundActiveCols N M L sites cutN r tree}

/-- For original r/20 radius in output coarse units, this radius
is floor((2L)r/10)=floor(Lr/5), in doubled FINE coordinates.
All inactive numeric columns in such a patch are retained. -/
def compoundWindows (sites:Seed→Finset (NativeSite M.val))
    (cutN:Paper.Lattice N) (r:ℝ) (tree:FineLink N→Bool) (radius:ℕ) :
    Windows (ActiveCol N M L sites cutN r tree) (FineCol N) where
  loc:=⟨Subtype.val,Subtype.val_injective⟩
  active:=compoundActiveCols N M L sites cutN r tree
  patch i:=actualFineMidWindow N radius i.val.1
  center i:=by
    simp [actualFineMidWindow,nativeSupSelf]
  live i:=i.property

def compoundFrozenVec (sites:Seed→Finset (NativeSite M.val))
    (cutN:Paper.Lattice N) (r:ℝ) (tree:FineLink N→Bool)
    (rawFrozen : FineCol N→ℝ) (q:FineCol N):ℝ :=
  if actualCompoundFrozenLink N M L sites cutN r tree q.1 then rawFrozen q else 0

variable {F B C K H : Type}[Fintype F] [Fintype B] [Fintype C] [Fintype K]
  [Fintype H] [DecidableEq F] [DecidableEq C]
/-- The actual whole parent selection is copied to all fine
two-component colors and each coarse noise color. -/
abbrev AffineSlot (F B H : Type) := H × InputRow F B
def actualAffineRowSelected (sf:H→F→Bool)(sb:H→B→Bool)
    (a:AffineSlot F B H):Bool:=
  match a.2 with
  | .inl (p,_,_)=>sf a.1 p
  | .inr (b,_)=>sb a.1 b

/-- Actual original (10.15) physical row before frozen contribution.
X is the same chart at copied Vbar, Q_b and X.M actual selected
predictor/carry. dF/Qb are the literal curvature and predictor
fine-coordinate derivatives at that chart, not arbitrary fit. -/
def rawAffineCoeff
    (X : H→Input (n := (N*2).val) (m := M.val) (F := F) (B := B) (C := C) (K := K))
    (w:H→ℝ) (dF:H→F→Fin 3→FineCol N→ℝ)
    (dQ:H→B→Fin 3→FineCol N→ℝ)
    (a:AffineSlot F B H)(q:FineCol N):ℝ:=
  Real.sqrt (w a.1) *
    match a.2 with
    | .inl (p,i,c)=> if i=0 then Real.sqrt (X a.1).cd*dF a.1 p c q
       else ∑ u:F×Fin 3,(X a.1).ell (p,c) u*dF a.1 u.1 u.2 q
    | .inr (b,c)=> -Real.sqrt (X a.1).κ*dQ a.1 b c q

def rawAffineOffset
    (X : H→Input (n := (N*2).val) (m := M.val) (F := F) (B := B) (C := C) (K := K))
    (w:H→ℝ)(a:AffineSlot F B H):ℝ:=
  let D:=(X a.1).eval
  Real.sqrt (w a.1) *
    match a.2 with
    | .inl (p,i,c)=>D.fine (p,i,c)-pull D (.inl (p,i,c))
    | .inr (b,c)=>D.noise (b,c)-pull D (.inr (b,c))

/-- Literal selected Rows with all possible parent rows. Unselected
rows exactly zero; this is equivalent to restricting the true selected
finite subtype. Frozen log contribution folded into f once. -/
def compoundSelectedRows
    (sites:Seed→Finset (NativeSite M.val)) (cutN:Paper.Lattice N)
    (r:ℝ)(tree:FineLink N→Bool)(rawFrozen:FineCol N→ℝ)
    (X : H→Input (n := (N*2).val) (m := M.val) (F := F) (B := B) (C := C) (K := K))
    (w:H→ℝ)(dF:H→F→Fin 3→FineCol N→ℝ)(dQ:H→B→Fin 3→FineCol N→ℝ)
    (sf:H→F→Bool)(sb:H→B→Bool) : Rows (FineCol N) (AffineSlot F B H) where
  L a q:=if actualAffineRowSelected sf sb a then rawAffineCoeff N M X w dF dQ a q else 0
  f a:=if actualAffineRowSelected sf sb a then rawAffineOffset N M X w a+
     ∑ q,rawAffineCoeff N M X w dF dQ a q*
        compoundFrozenVec N M L sites cutN r tree rawFrozen q else 0

/-- The actual affine read at selected active coordinates equals
the physical raw row at active+held frozen, with tree zero. This is
the exact input to fullSelectedGram/Source, no dropped frozen offset. -/
theorem actualCompoundAffineRead
    (sites:Seed→Finset (NativeSite M.val)) (cutN:Paper.Lattice N)
    (r:ℝ)(tree:FineLink N→Bool)(radius:ℕ)(rawFrozen z:FineCol N→ℝ)
    (X : H→Input (n := (N*2).val) (m := M.val) (F := F) (B := B) (C := C) (K := K))
    (w:H→ℝ)(dF:H→F→Fin 3→FineCol N→ℝ)(dQ:H→B→Fin 3→FineCol N→ℝ)
    (sf:H→F→Bool)(sb:H→B→Bool)(a:AffineSlot F B H)
    (ha:actualAffineRowSelected sf sb a=true):
    (compoundSelectedRows N M L sites cutN r tree rawFrozen X w dF dQ sf sb).f a+
      ∑ q,(compoundWindows N M L sites cutN r tree radius).coeff
        (compoundSelectedRows N M L sites cutN r tree rawFrozen X w dF dQ sf sb) a q*z q =
      rawAffineOffset N M X w a +
      ∑ q,rawAffineCoeff N M X w dF dQ a q*
        ((if q∈compoundActiveCols N M L sites cutN r tree then z q else 0)+
          compoundFrozenVec N M L sites cutN r tree rawFrozen q) :=by
  simp [compoundSelectedRows,ha,Windows.coeff,compoundWindows,
    mul_add,Finset.sum_add_distrib,ite_mul,mul_ite,add_assoc,add_comm,add_left_comm]

#print axioms actualCompoundAffineRead
end Step17Source.Occupied.HardTwo

namespace Step17Source.Occupied.HardTwo
open XuGap.ActualPhysicalWindowResidual851 XuGap.ActualSelectedGramWindowBinding851
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
open scoped BigOperators
variable (N M : ℕ+) (L : ℕ)
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed : Type} [Fintype Seed]

/-- Full original principal-column roster, including inactive
columns. For the identity-completed inactive Gram columns the
same physical window read is retained, not an arbitrary block. -/
def compoundFullWindowRoster (radius:ℕ) : NativeWindowRoster (FineCol N) where
  patch q:=actualFineMidWindow N radius q.1
  center q:=by simp [actualFineMidWindow,nativeSupSelf]

theorem compoundWindowRoster_match
    (sites:Seed→Finset (NativeSite M.val)) (cutN:Paper.Lattice N)
    (r:ℝ)(tree:FineLink N→Bool)(radius:ℕ)
    (i:ActiveCol N M L sites cutN r tree):
    (compoundFullWindowRoster N radius).patch
      ((compoundWindows N M L sites cutN r tree radius).loc i)=
      (compoundWindows N M L sites cutN r tree radius).patch i:=rfl

#print axioms compoundWindowRoster_match
end Step17Source.Occupied.HardTwo
