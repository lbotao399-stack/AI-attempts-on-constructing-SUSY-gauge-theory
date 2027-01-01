import ActualOldLaterResolvedWickCommonRead432
import ActualOldPhysicalPrimitivePriceCarrier432

/-! Direct primitive-to-O/C PRICE population for the actual
corrected nine-field resolved W, not separate arbitrary wo/wp.
The primitive prices are the original per-label protected
weighted operand receipts; the original actual physical
three-list constructors propagate these prices on the very
same dependent labels. The original row-cap theorems are
applied to the proof-only carrier (unit weight, price already
weighted), never to a collapsed numerical signed matrix. -/
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948 OriginalActualThreeListPhysicalPaths851
open OriginalActualThreeListOpenPairPaths851 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}{Read:Type}{agree:Read→Prop}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "F" => Slot N.val
local notation "C" => Slot M.val

structure ActualOldWickPrimitivePrice432 (W:ActualOldResolvedWick432 N M Read) where
  Pplus:∀i j,W.Pplus.bank.Path i j→ℝ
  J:∀i j,W.J.bank.Path i j→ℝ
  Pminus:∀i j,W.Pminus.bank.Path i j→ℝ
  P:∀i j,W.P.bank.Path i j→ℝ
  Pc:∀i j,W.Pc.bank.Path i j→ℝ
  M0:∀i j,W.M0.bank.Path i j→ℝ
  Mc:∀i j,W.Mc.bank.Path i j→ℝ
  Ep:∀i j,W.Ep.bank.Path i j→ℝ
  Eh:∀i j,W.Eh.bank.Path i j→ℝ

namespace ActualOldWickPrimitivePrice432
variable {W:ActualOldResolvedWick432 N M Read}(p:ActualOldWickPrimitivePrice432 W)
def carrierPlus:=actualOldPriceCarrier432 W.Pplus.bank p.Pplus
def carrierJ:=actualOldPriceCarrier432 W.J.bank p.J
def carrierMinus:=actualOldPriceCarrier432 W.Pminus.bank p.Pminus
def carrierP:=actualOldPriceCarrier432 W.P.bank p.P
def carrierPc:=actualOldPriceCarrier432 W.Pc.bank p.Pc
def carrierM:=actualOldPriceCarrier432 W.M0.bank p.M0
def carrierMc:=actualOldPriceCarrier432 W.Mc.bank p.Mc
def carrierEp:=actualOldPriceCarrier432 W.Ep.bank p.Ep
def carrierEh:=actualOldPriceCarrier432 W.Eh.bank p.Eh

def openCarrier:PathMatrix (ActualSlots F) (SignedSlot C):=
  actualOpenPath p.carrierPlus p.carrierJ p.carrierPc p.carrierMinus p.carrierP
    p.carrierEp p.carrierEh
def pairCarrier:PathMatrix (ActualSlots F) (ActualSlots F):=
  actualContinuedPairPath p.carrierPlus p.carrierJ p.carrierPc p.carrierMinus p.carrierP
    p.carrierM p.carrierMc

/-- Same actual dependent structural O/C labels, and their
positive original weighted numeric operand prices. -/
def wo(i:ActualSlots F)(j:SignedSlot C)
    (q:(actualOldResolvedOpen432 N M W).bank.Path i j):ℝ:=
  ‖p.openCarrier.coef i j q‖*p.openCarrier.weight i j q
def wp(i j:ActualSlots F)
    (q:(actualOldResolvedPair432 N M W).bank.Path i j):ℝ:=
  ‖p.pairCarrier.coef i j q‖*p.pairCarrier.weight i j q

theorem wo_nonneg(i j q):0≤p.wo i j q:=
  mul_nonneg (norm_nonneg _) (p.openCarrier.weight_nonneg i j q)
theorem wp_nonneg(i j q):0≤p.wp i j q:=
  mul_nonneg (norm_nonneg _) (p.pairCarrier.weight_nonneg i j q)

/-- The ORIGINAL measured fixed input/fine end row scale is
used on true carrier transpose Ep and Eh, not reverse coarse
row. Its bound supplies the exact finite wo price. -/
theorem open_row
    (rp rm sj P e:ℝ)(hrp:0≤rp)(hrm:0≤rm)(hsj:0≤sj)(hP:0≤P)(he:0≤e)
    (hp:PathBoth p.carrierPlus rp)(hm:PathBoth p.carrierMinus rm)
    (hj:PathBoth p.carrierJ sj)(hP0:PathBoth p.carrierP P)(hPc:PathBoth p.carrierPc P)
    (hep:PathRow (transposePath p.carrierEp) e)(heh:PathRow p.carrierEh e):
    PathRow p.openCarrier ((rp*sj+(P+1))*e+(rm+(P+1))*e):=
  actualOpenPath_row _ _ _ _ _ _ _ rp rm sj P e hrp hrm hsj hP he
    hp hm hj hP0 hPc hep heh

theorem pair_rows
    (rp rm sj P b:ℝ)(hrp:0≤rp)(hrm:0≤rm)(hsj:0≤sj)(hP:0≤P)(hb:0≤b)
    (hp:PathBoth p.carrierPlus rp)(hm:PathBoth p.carrierMinus rm)
    (hj:PathBoth p.carrierJ sj)(hP0:PathBoth p.carrierP P)(hPc:PathBoth p.carrierPc P)
    (hM:PathBoth p.carrierM b)(hMc:PathBoth p.carrierMc b):
    PathBoth p.pairCarrier (2*(2*(rm+(P+1))*b*(rp*sj+(P+1)))):=
  actualPairPathBoth _ _ _ _ _ _ _ rp rm sj P b hrp hrm hsj hP hb
    hp hm hj hP0 hPc hM hMc

theorem wo_row (s:ℝ)(hs:PathRow p.openCarrier s)(i:ActualSlots F):
    (∑j:SignedSlot C, @Finset.sum ((actualOldResolvedOpen432 N M W).bank.Path i j)
      ℝ _ (@Finset.univ _ ((actualOldResolvedOpen432 N M W).bank.finite i j)) (p.wo i j))≤s:=
  hs i

theorem wp_row (b:ℝ)(hb:PathBoth p.pairCarrier b)(i:ActualSlots F):
    (∑j:ActualSlots F, @Finset.sum ((actualOldResolvedPair432 N M W).bank.Path i j)
      ℝ _ (@Finset.univ _ ((actualOldResolvedPair432 N M W).bank.finite i j)) (p.wp i j))≤b:=
  hb.1 i

end ActualOldWickPrimitivePrice432

namespace ActualOldPathCarrierBound432
variable {f c:Type}[Fintype f][DecidableEq f][Fintype c]
variable {Pplus Pplus' J J' Pc Pc' Pminus Pminus' P P' M M' Mc Mc':PathMatrix f f}
variable {Ep Ep':PathMatrix c f}{Eh Eh':PathMatrix f c}

def creation(hp:ActualOldPathCarrierBound432 Pplus Pplus')
    (hj:ActualOldPathCarrierBound432 J J')(hc:ActualOldPathCarrierBound432 Pc Pc'):
    ActualOldPathCarrierBound432 (actualCreationPath Pplus J Pc)
      (actualCreationPath Pplus' J' Pc'):=
  ((hp.mul hj).transpose).col
    ((hc.col zero).col (one.col zero))

def removal(hm:ActualOldPathCarrierBound432 Pminus Pminus')
    (hp:ActualOldPathCarrierBound432 P P'):
    ActualOldPathCarrierBound432 (actualRemovalPath Pminus P)
      (actualRemovalPath Pminus' P'):=
  hm.row ((zero.row hp.adj).row (zero.row one))

def physicalOpen(hp:ActualOldPathCarrierBound432 Pplus Pplus')
    (hj:ActualOldPathCarrierBound432 J J')(hc:ActualOldPathCarrierBound432 Pc Pc')
    (hm:ActualOldPathCarrierBound432 Pminus Pminus')(hP:ActualOldPathCarrierBound432 P P')
    (he:ActualOldPathCarrierBound432 Ep Ep')(hh:ActualOldPathCarrierBound432 Eh Eh'):
    ActualOldPathCarrierBound432 (actualOpenPath Pplus J Pc Pminus P Ep Eh)
      (actualOpenPath Pplus' J' Pc' Pminus' P' Ep' Eh'):=
  (he.mul (creation hp hj hc)).transpose.col ((removal hm hP).mul hh)

def physicalPair(hp:ActualOldPathCarrierBound432 Pplus Pplus')
    (hj:ActualOldPathCarrierBound432 J J')(hc:ActualOldPathCarrierBound432 Pc Pc')
    (hm:ActualOldPathCarrierBound432 Pminus Pminus')(hP:ActualOldPathCarrierBound432 P P')
    (hM:ActualOldPathCarrierBound432 M M')(hMc:ActualOldPathCarrierBound432 Mc Mc'):
    ActualOldPathCarrierBound432 (actualContinuedPairPath Pplus J Pc Pminus P M Mc)
      (actualContinuedPairPath Pplus' J' Pc' Pminus' P' M' Mc'):=
  let Y:=removal hm hP
  let X:=creation hp hj hc
  (((Y.mul hM).mul X).transpose.add ((Y.mul hMc).mul X)).continued actualSide

end ActualOldPathCarrierBound432

variable {W W':ActualOldResolvedWick432 N M Read}
variable (p:ActualOldWickPrimitivePrice432 W)
variable (H:ActualOldResolvedWickReadAgreement432 W W' agree)

structure ActualOldWickPriceOnChart432 where
  hPlus:ActualOldPathCarrierBound432 p.carrierPlus W'.Pplus.bank
  hJ:ActualOldPathCarrierBound432 p.carrierJ W'.J.bank
  hMinus:ActualOldPathCarrierBound432 p.carrierMinus W'.Pminus.bank
  hP:ActualOldPathCarrierBound432 p.carrierP W'.P.bank
  hPc:ActualOldPathCarrierBound432 p.carrierPc W'.Pc.bank
  hM:ActualOldPathCarrierBound432 p.carrierM W'.M0.bank
  hMc:ActualOldPathCarrierBound432 p.carrierMc W'.Mc.bank
  hEp:ActualOldPathCarrierBound432 p.carrierEp W'.Ep.bank
  hEh:ActualOldPathCarrierBound432 p.carrierEh W'.Eh.bank

namespace ActualOldWickPriceOnChart432
variable {p:ActualOldWickPrimitivePrice432 W}
variable (Q:ActualOldWickPriceOnChart432 (W':=W') p)

def openBound:
    ActualOldPathCarrierBound432 p.openCarrier (actualOldResolvedOpen432 N M W').bank:=
  ActualOldPathCarrierBound432.physicalOpen Q.hPlus Q.hJ Q.hPc Q.hMinus Q.hP Q.hEp Q.hEh

def pairBound:
    ActualOldPathCarrierBound432 p.pairCarrier (actualOldResolvedPair432 N M W').bank:=
  ActualOldPathCarrierBound432.physicalPair Q.hPlus Q.hJ Q.hPc Q.hMinus Q.hP Q.hM Q.hMc

/-- Shape equality is precisely the same actual finite structural
recursion as the paired physical read relation (ordinary path
product/sum, true list branch, same-side half orientation).
No arbitrary choice of target or collapsed absolute. -/
theorem wo_dominates
    (hShape:∀i j q,Q.openBound.shape i j q=H.physicalOpen.shape i j q)
    (i:ActualSlots F)(j:SignedSlot C)(q:(actualOldResolvedOpen432 N M W).bank.Path i j):
    ‖(actualOldResolvedOpen432 N M W').bank.coef i j (H.physicalOpen.shape i j q)‖≤p.wo i j q:=by
  rw [←hShape]
  unfold ActualOldWickPrimitivePrice432.wo
  rw [Q.openBound.unitWeight i j q,mul_one]
  exact Q.openBound.bound i j q

theorem wp_dominates
    (hShape:∀i j q,Q.pairBound.shape i j q=H.physicalPair.shape i j q)
    (i j:ActualSlots F)(q:(actualOldResolvedPair432 N M W).bank.Path i j):
    ‖(actualOldResolvedPair432 N M W').bank.coef i j (H.physicalPair.shape i j q)‖≤p.wp i j q:=by
  rw [←hShape]
  unfold ActualOldWickPrimitivePrice432.wp
  rw [Q.pairBound.unitWeight i j q,mul_one]
  exact Q.pairBound.bound i j q


/-- The same native composite path weight is also paid. This
is the physical support-weight bound, not merely raw coefficient
domination for the finite p_next receiver. -/
theorem wo_weighted_dominates
    (hShape:∀i j q,Q.openBound.shape i j q=H.physicalOpen.shape i j q)
    (i:ActualSlots F)(j:SignedSlot C)(q:(actualOldResolvedOpen432 N M W).bank.Path i j):
    ‖(actualOldResolvedOpen432 N M W').bank.coef i j (H.physicalOpen.shape i j q)‖*
      (actualOldResolvedOpen432 N M W').bank.weight i j (H.physicalOpen.shape i j q)≤p.wo i j q:=by
  rw [←hShape]
  unfold ActualOldWickPrimitivePrice432.wo
  rw [Q.openBound.unitWeight i j q,mul_one]
  exact Q.openBound.weightedBound i j q

theorem wp_weighted_dominates
    (hShape:∀i j q,Q.pairBound.shape i j q=H.physicalPair.shape i j q)
    (i j:ActualSlots F)(q:(actualOldResolvedPair432 N M W).bank.Path i j):
    ‖(actualOldResolvedPair432 N M W').bank.coef i j (H.physicalPair.shape i j q)‖*
      (actualOldResolvedPair432 N M W').bank.weight i j (H.physicalPair.shape i j q)≤p.wp i j q:=by
  rw [←hShape]
  unfold ActualOldWickPrimitivePrice432.wp
  rw [Q.pairBound.unitWeight i j q,mul_one]
  exact Q.pairBound.weightedBound i j q

end ActualOldWickPriceOnChart432

end
end Step17Source.Occupied.Marked
