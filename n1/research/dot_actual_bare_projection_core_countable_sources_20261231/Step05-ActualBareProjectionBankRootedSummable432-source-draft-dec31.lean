import Step05ActualBareProjectionRootedLabelSummable432
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-! Exact actual countable projection bank row absolute summability,
not merely the decoded nonidentity label series. The original single
Unit identity branch is retained, finite in the finite site row.
ReadMap and weight are literal original encoder, unchanged. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix
open scoped Matrix Matrix.Norms.L2Operator BigOperators
variable {N:ℕ+}{Read:Type}

def actualBareProjectionRootedFullEquiv432 (i:SpinSite N):
    ((SpinSite N×Unit)⊕(Σ j:SpinSite N,ActualBareNonIdentityLabel432 N i j))≃
      (Σ j:SpinSite N,ActualBareProjectionLabel432 N i j) where
  toFun
  | .inl ⟨j,u⟩=>⟨j,.inl u⟩
  | .inr ⟨j,p⟩=>⟨j,.inr p⟩
  invFun
  | ⟨j,.inl u⟩=>.inl ⟨j,u⟩
  | ⟨j,.inr p⟩=>.inr ⟨j,p⟩
  left_inv:=by rintro (⟨j,u⟩|⟨j,p⟩) <;> rfl
  right_inv:=by rintro ⟨j,u|p⟩ <;> rfl

def actualBareProjectionRootedEncoderEquiv432 (V:Paper.GaugeField N)
    (readMap:ActualMidStoredLink432 N→List Read)(stride:ℕ)(a:ℝ)(i:SpinSite N):
    (Σ j:SpinSite N,ActualBareProjectionLabel432 N i j)≃
      (Σ j:SpinSite N,(actualBareInitialMIDColorProjectionBank V readMap stride a).Path i j) where
  toFun:=fun ⟨j,p⟩=>⟨j,actualBareProjectionEncode432 V readMap stride a i j p⟩
  invFun:=fun ⟨j,p⟩=>⟨j,actualBareProjectionDecode432 V readMap stride a i j p⟩
  left_inv:=by
    rintro ⟨j,p⟩
    simp only [actualBareProjectionDecodeEncode432]
  right_inv:=by
    rintro ⟨j,p⟩
    simp only [actualBareProjectionEncodeDecode432]

def actualBareProjectionRootedFullPrice432 (V:Paper.GaugeField N)(stride:ℕ)(a:ℝ)
    (i:SpinSite N)(p:Σ j:SpinSite N,ActualBareProjectionLabel432 N i j):ℝ:=
  actualBareProjectionLabelWeight432 stride a i p.1 p.2*
    ‖actualBareProjectionLabelValue432 V i p.1 p.2‖

def actualBareProjectionBankRootedPrice432 (V:Paper.GaugeField N)
    (readMap:ActualMidStoredLink432 N→List Read)(stride:ℕ)(a:ℝ)(i:SpinSite N)
    (p:Σ j:SpinSite N,(actualBareInitialMIDColorProjectionBank V readMap stride a).Path i j):ℝ:=
  (actualBareInitialMIDColorProjectionBank V readMap stride a).weight i p.1 p.2*
    ‖(actualBareInitialMIDColorProjectionBank V readMap stride a).coeff i p.1 p.2‖

theorem actualBareProjectionBankRootedPriceEncode432 (V:Paper.GaugeField N)
    (readMap:ActualMidStoredLink432 N→List Read)(stride:ℕ)(a:ℝ)(i:SpinSite N)
    (p:Σ j:SpinSite N,ActualBareProjectionLabel432 N i j):
    actualBareProjectionBankRootedPrice432 V readMap stride a i
      (actualBareProjectionRootedEncoderEquiv432 V readMap stride a i p)=
    actualBareProjectionRootedFullPrice432 V stride a i p:=by
  rcases p with ⟨j,p⟩
  unfold actualBareProjectionBankRootedPrice432 actualBareProjectionRootedFullPrice432
  simp only [actualBareProjectionRootedEncoderEquiv432,
    actualBareProjectionEncodeWeight432,actualBareProjectionEncodeCoeff432]

theorem actualBareProjectionBankRootedPriceSummable432 (V:Paper.GaugeField N)
    (readMap:ActualMidStoredLink432 N→List Read)(stride:ℕ)(a:ℝ)(i:SpinSite N)
    (h d t:ℝ)(hh:0≤h)(hd:0≤d)(hd1:d<1)(ht:0≤t)
    (hH:∀i:SpinSite N,∑j:SpinSite N,actualBareHullWeight432 1 stride a*
      ‖actualBareEncoderSpinBlock432 (actualBareMIDH V) i j‖≤h)
    (hD:∀i:SpinSite N,∑j:SpinSite N,actualBareHullWeight432 (2*actualBareSignBlockLength) stride a*
      ‖actualBareEncoderSpinBlock432 (actualBareMIDCappedPower actualBareSignBlockLength V) i j‖≤d)
    (hT:∀i:SpinSite N,∑j:SpinSite N,actualBareHullWeight432 2 stride a*
      ‖actualBareEncoderSpinBlock432 (actualBareMIDSlack V) i j‖≤t):
    Summable (actualBareProjectionBankRootedPrice432 V readMap stride a i):=by
  classical
  have hn:=actualBareProjectionRootedNonidentitySummable432 V stride a i h d t
    hh hd hd1 ht hH hD hT
  let f:=fun p:((SpinSite N×Unit)⊕(Σ j:SpinSite N,ActualBareNonIdentityLabel432 N i j))=>
    actualBareProjectionRootedFullPrice432 V stride a i (actualBareProjectionRootedFullEquiv432 i p)
  have hleft:Summable (f∘Sum.inl):=summable_fintype _
  have hright:Summable (f∘Sum.inr):=hn
  have hfull:Summable (actualBareProjectionRootedFullPrice432 V stride a i):=
    (actualBareProjectionRootedFullEquiv432 i).summable_iff.mp (Summable.sum f hleft hright)
  apply (actualBareProjectionRootedEncoderEquiv432 V readMap stride a i).summable_iff.mp
  simpa only [actualBareProjectionBankRootedPriceEncode432] using hfull

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualBareProjectionBankRootedPriceSummable432
