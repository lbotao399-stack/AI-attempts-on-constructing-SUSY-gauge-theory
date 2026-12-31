import ActualOldNativeCenteredForestCore432
import OriginalActualNativeSignedPathSeam948
import ActualOldChronologicalInheritedExterior432
import ActualOldPrincipalTwoOpenCover432

/-! Actual old finite prepared short two-leg numerical reading,
before projection and before absolute. The original regular E
log roster at identity (not e^E or a chosen component product)
supplies the finite labels, cover numbers and exterior values.
Half-period ties are separate equal-weight signed cover lifts.
No assertion that a chosen finite roster is the complete actual
fitted regular array: that producer receipt remains necessary. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathSeam948
  XuGap.ActualReplicaPlaquette851
open OriginalActualThreeListArgumentMatrices948
  XuGap.ActualExteriorCoefficientRead851
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]

def actualOldShortResidue432 (x y:Site n)(i:Fin 4):ℕ:=
  (actualOldNativeCoord432 y i-actualOldNativeCoord432 x i).val

def actualOldShortTie432 (x y:Site n)(i:Fin 4):Prop:=
  2*actualOldShortResidue432 x y i=n

abbrev ActualOldShortTieChoice432 (x y:Site n):Type:=
  {b:Fin 4→Bool // ∀i:Fin 4,b i=true→actualOldShortTie432 x y i}

local instance (x y:Site n):Fintype (ActualOldShortTieChoice432 x y):=by
  classical infer_instance

local instance (x y:Site n):Nonempty (ActualOldShortTieChoice432 x y):=
  ⟨⟨fun _=>false,by simp⟩⟩

/-- Unique least signed coordinate representative away from a
half-period; BOTH signs at a true tie. No numerical-zero
condition selects or deduplicates the actual displacement. -/
def actualOldShortCenteredLift432 (x y:Site n)
    (b:ActualOldShortTieChoice432 x y):LiftVector:=
  fun i=>let r:=actualOldShortResidue432 x y i
    if n<2*r ∨ b.val i=true then (r:ℤ)-(n:ℤ) else (r:ℤ)

/-- Each actual lifted path ends at the same original second
physical site, including the two half-period choices. -/
theorem actualOldShortCenteredLift_end432 (x y:Site n)
    (b:ActualOldShortTieChoice432 x y):
    endSigned x (canonicalRoute (actualOldShortCenteredLift432 x y b))=y:=by
  apply siteCoordInjective
  intro i
  change actualOldNativeCoord432 (endSigned _ _) i=actualOldNativeCoord432 y i
  rw [actualOldNativeCoordEndSigned432,canonicalRoute_net]
  unfold actualOldShortCenteredLift432
  dsimp
  have h:(actualOldShortResidue432 x y i:ZMod n)=
      actualOldNativeCoord432 y i-actualOldNativeCoord432 x i:=by
    unfold actualOldShortResidue432
    exact ZMod.natCast_zmod_val _
  split
  · push_cast
    rw [ZMod.natCast_self,sub_zero,h]
    ring
  · push_cast
    rw [h]
    ring

/-- All genuinely tied choices get the same fraction. The sum
over choices is 1; cardinal is 2^(number of tied axes), since
each non-tied axis has exactly the false bit. -/
def actualOldShortTieWeight432 (x y:Site n):ℂ:=
  1/(Fintype.card (ActualOldShortTieChoice432 x y):ℂ)

theorem actualOldShortTieWeight_sum432 (x y:Site n):
    (∑b:ActualOldShortTieChoice432 x y,actualOldShortTieWeight432 x y)=1:=by
  have h:Fintype.card (ActualOldShortTieChoice432 x y)>0:=Fintype.card_pos
  have hC:(Fintype.card (ActualOldShortTieChoice432 x y):ℂ)≠0:=by exact_mod_cast h.ne'
  simp [actualOldShortTieWeight432,Finset.sum_const, nsmul_eq_mul,hC]

/-- Complete actual identity regular E log array, prior to
exponent copies, in its native OLD physical slots. Cover is
the original complete support's connected-ball cover count. -/
structure ActualOldPreparedRegularIdentity432 (n:ℕ)(E:Type)
    [DecidableEq E][LinearOrder (SignedSlot (Slot n))] where
  labels:Finset E
  cover:E→ℕ
  value:E→OldInheritedExt432 n

variable {E:Type}[DecidableEq E][LinearOrder (SignedSlot (Slot n))]

/-- Original physical particle-hole ORDER, not the arbitrary
chosen canonical basis order. Correct the coefficient by the
sign of ordering the two distinct signed slots. -/
def actualOldPreparedParticleHoleCoefficient432 (F:OldInheritedExt432 n)
    (u v:Slot n):ℂ:=
  let a:SignedSlot (Slot n):=.inl u
  let b:SignedSlot (Slot n):=.inr v
  (if a<b then 1 else -1)*actualOutputCoefficient {a,b} F

def actualOldPreparedShortPair432 (L:ℕ)(R:ActualOldPreparedRegularIdentity432 n E)
    (u v:Slot n):ℂ:=
  ∑e∈R.labels,(if (R.cover e)^3<L then
    actualOldPreparedParticleHoleCoefficient432 (R.value e) u v else 0)

/-- Complete true finite signed average over the old physical
first slot site. Each physical ordered pair is read at every
actual tied lift with its OWN old spin seam removed (the
real +/- sign is its own inverse). This is k on the cover,
not its projected J or an absolute assignment bank. -/
def actualOldPreparedShortLiftKernel432 (L:ℕ)
    (R:ActualOldPreparedRegularIdentity432 n E)(z:LiftVector)
    (a b:ActualOldSpinColor432):ℂ:=
  (1/(Fintype.card (Site n):ℂ))*
    ∑x:Site n,∑y:Site n,∑c:ActualOldShortTieChoice432 x y,
      if actualOldShortCenteredLift432 x y c=z then
        actualOldShortTieWeight432 x y*
          signedPathSeam x (canonicalRoute z)*
          actualOldPreparedShortPair432 L R (x,a.1,a.2) (y,b.1,b.2)
      else 0

def actualOldPreparedShortCoverKernel432 (L:ℕ)
    (R:ActualOldPreparedRegularIdentity432 n E)(z:LiftVector):
    Matrix ActualOldSpinColor432 ActualOldSpinColor432 ℂ:=
  fun a b=>actualOldPreparedShortLiftKernel432 L R z a b

end
end Step17Source.Occupied.Marked
