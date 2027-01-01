import ActualOldHistoryPrimitiveBorelCertificate432

/-! Literal actual rectangular physical AF/AG and KT/Gram
operations in fixed-label Borel family. Preserve star z BEFORE
adjoint and full color products. Each bank field is existing
actual source operation; no alternate numerical inverse. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix MeasureTheory
open scoped BigOperators Matrix
noncomputable section
variable {Z I J K Read:Type}[MeasurableSpace Z]
namespace ActualOldFixedPathBorel432
def row(A:ActualOldFixedPathBorel432 Z I K Read)(B:ActualOldFixedPathBorel432 Z J K Read):
    ActualOldFixedPathBorel432 Z (I⊕J) K Read where
  Path i j:=Sum.elim (fun q=>A.Path q j) (fun q=>B.Path q j) i
  coeff z:=(A.bank z).row (B.bank z) |>.coeff
  lift i j:=match i with | .inl q=>A.lift q j | .inr q=>B.lift q j
  reads z:=(A.bank z).row (B.bank z) |>.reads
  weight z:=(A.bank z).row (B.bank z) |>.weight
  weight_nonneg z:=((A.bank z).row (B.bank z)).weight_nonneg
  measurableCoeff i j p a b:=by
    cases i with
    | inl q=>exact A.measurableCoeff q j p a b
    | inr q=>exact B.measurableCoeff q j p a b

def left(A:ActualOldFixedPathBorel432 Z (I⊕J) K Read):ActualOldFixedPathBorel432 Z I K Read where
  Path i j:=A.Path (.inl i) j
  coeff z i j:=A.coeff z (.inl i) j
  lift i j:=A.lift (.inl i) j
  reads z i j:=A.reads z (.inl i) j
  weight z i j:=A.weight z (.inl i) j
  weight_nonneg z i j:=A.weight_nonneg z (.inl i) j
  measurableCoeff i j p a b:=A.measurableCoeff (.inl i) j p a b

def right(A:ActualOldFixedPathBorel432 Z (I⊕J) K Read):ActualOldFixedPathBorel432 Z J K Read where
  Path i j:=A.Path (.inr i) j
  coeff z i j:=A.coeff z (.inr i) j
  lift i j:=A.lift (.inr i) j
  reads z i j:=A.reads z (.inr i) j
  weight z i j:=A.weight z (.inr i) j
  weight_nonneg z i j:=A.weight_nonneg z (.inr i) j
  measurableCoeff i j p a b:=A.measurableCoeff (.inr i) j p a b

variable {N M:ℕ+}
def AF(S:ActualOldFixedPathBorel432 Z (SpinSite N) (SpinSite M) Read)(wave:Z→ℂ)
    (hw:Measurable wave):
    ActualOldFixedPathBorel432 Z (SpinCompression N M) (SpinSite N) Read where
  Path i j:=match i with
    | .inl _=>Unit
    | .inr q=>S.Path j q.val
  coeff z:=(actualColorAF (S.bank z) (wave z)).coeff
  lift i j:=match i with
    | .inl _=>fun _=>0
    | .inr q=>fun p=>-(S.lift j q.val p)
  reads z:=(actualColorAF (S.bank z) (wave z)).reads
  weight z:=(actualColorAF (S.bank z) (wave z)).weight
  weight_nonneg z:=(actualColorAF (S.bank z) (wave z)).weight_nonneg
  measurableCoeff i j p a b:=by
    cases i with
    | inl q=>exact measurable_const
    | inr q=>
      exact (Complex.continuous_exp.measurable.comp (hw.div_const 2)).mul
        (S.measurableCoeff j q.val p b a).star

def AG(S:ActualOldFixedPathBorel432 Z (SpinSite N) (SpinSite M) Read)(wave:Z→ℂ)
    (hw:Measurable wave):
    ActualOldFixedPathBorel432 Z (SpinCompression N M) (SpinSite M) Read where
  Path i j:=match i with
    | .inl q=>S.Path q.val j
    | .inr _=>Unit
  coeff z:=(actualColorAG (S.bank z) (wave z)).coeff
  lift i j:=match i with
    | .inl q=>S.lift q.val j
    | .inr _=>fun _=>0
  reads z:=(actualColorAG (S.bank z) (wave z)).reads
  weight z:=(actualColorAG (S.bank z) (wave z)).weight
  weight_nonneg z:=(actualColorAG (S.bank z) (wave z)).weight_nonneg
  measurableCoeff i j p a b:=by
    cases i with
    | inl q=>exact (Complex.continuous_exp.measurable.comp (hw.div_const 2)).mul
      (S.measurableCoeff q.val j p a b)
    | inr q=>exact measurable_const

def stationaryC(G P:ActualOldFixedPathBorel432 Z (SpinSite N) (SpinSite N) Read):=
  (((constant ActualCountableColorPath.one).add (P.scale (fun _=>-1) measurable_const)).mul G).mul P

def gram(S:ActualOldFixedPathBorel432 Z (SpinSite N) (SpinSite M) Read)
    (P B:ActualOldFixedPathBorel432 Z (SpinSite N) (SpinSite N) Read)
    (H:ActualOldFixedPathBorel432 Z (SpinSite M) (SpinSite M) Read)
    (wave:Z→ℂ)(hw:Measurable wave):=
  let RF:=(AF S wave hw).mul B
  let RFsharp:=((AF S (fun z=>star (wave z)) hw.star).mul B).adj
  let RG:=AG S wave hw
  let RGsharp:=(AG S (fun z=>star (wave z)) hw.star).adj
  let Hc:=(constant ActualCountableColorPath.one).add (H.scale (fun _=>-1) measurable_const)
  ((RF.mul P).mul RFsharp).add ((RG.mul Hc).mul RGsharp)

def KT(S:ActualOldFixedPathBorel432 Z (SpinSite N) (SpinSite M) Read)
    (P B:ActualOldFixedPathBorel432 Z (SpinSite N) (SpinSite N) Read)
    (H:ActualOldFixedPathBorel432 Z (SpinSite M) (SpinSite M) Read)
    (Inv:ActualOldFixedPathBorel432 Z (SpinCompression N M) (SpinCompression N M) Read)
    (wave:Z→ℂ)(hw:Measurable wave):=
  let F:=(P.mul ((AF S (fun z=>star (wave z)) hw.star).mul B).adj).mul Inv
  let G:=(((constant ActualCountableColorPath.one).add (H.scale (fun _=>-1) measurable_const)).mul
    (AG S (fun z=>star (wave z)) hw.star).adj).mul Inv
  F.row G

def internal(S:ActualOldFixedPathBorel432 Z (SpinSite N) (SpinSite M) Read)
    (B:ActualOldFixedPathBorel432 Z (SpinSite N) (SpinSite N) Read)
    (KT0:ActualOldFixedPathBorel432 Z (SpinSite N⊕SpinSite M) (SpinCompression N M) Read)
    (wave:Z→ℂ)(hw:Measurable wave):=
  (B.mul KT0.left).mul (AF S wave hw)

def particleEnd(S:ActualOldFixedPathBorel432 Z (SpinSite N) (SpinSite M) Read)
    (KT0:ActualOldFixedPathBorel432 Z (SpinSite N⊕SpinSite M) (SpinCompression N M) Read)
    (wave:Z→ℂ)(hw:Measurable wave):=
  KT0.right.mul (AF S wave hw)

def holeEnd(S:ActualOldFixedPathBorel432 Z (SpinSite N) (SpinSite M) Read)
    (B:ActualOldFixedPathBorel432 Z (SpinSite N) (SpinSite N) Read)
    (H:ActualOldFixedPathBorel432 Z (SpinSite M) (SpinSite M) Read)
    (KT0:ActualOldFixedPathBorel432 Z (SpinSite N⊕SpinSite M) (SpinCompression N M) Read)
    (wave:Z→ℂ)(hw:Measurable wave):=
  ((B.mul KT0.left).mul (AG S wave hw)).mul H

@[simp] theorem AF_bank(S:ActualOldFixedPathBorel432 Z (SpinSite N) (SpinSite M) Read)
    (wave:Z→ℂ)(hw:Measurable wave)(z:Z):
    (AF S wave hw).bank z=actualColorAF (S.bank z) (wave z):=rfl
@[simp] theorem AG_bank(S:ActualOldFixedPathBorel432 Z (SpinSite N) (SpinSite M) Read)
    (wave:Z→ℂ)(hw:Measurable wave)(z:Z):
    (AG S wave hw).bank z=actualColorAG (S.bank z) (wave z):=rfl
@[simp] theorem gram_bank(S:ActualOldFixedPathBorel432 Z (SpinSite N) (SpinSite M) Read)
    (P B:ActualOldFixedPathBorel432 Z (SpinSite N) (SpinSite N) Read)
    (H:ActualOldFixedPathBorel432 Z (SpinSite M) (SpinSite M) Read)
    (wave:Z→ℂ)(hw:Measurable wave)(z:Z):
    (gram S P B H wave hw).bank z=actualColorGram (S.bank z) (P.bank z) (B.bank z)
      (H.bank z) (wave z):=by simp [gram,actualColorGram]
@[simp] theorem KT_bank(S:ActualOldFixedPathBorel432 Z (SpinSite N) (SpinSite M) Read)
    (P B:ActualOldFixedPathBorel432 Z (SpinSite N) (SpinSite N) Read)
    (H:ActualOldFixedPathBorel432 Z (SpinSite M) (SpinSite M) Read)
    (Inv:ActualOldFixedPathBorel432 Z (SpinCompression N M) (SpinCompression N M) Read)
    (wave:Z→ℂ)(hw:Measurable wave)(z:Z):
    (KT S P B H Inv wave hw).bank z=actualColorKT (S.bank z) (P.bank z) (B.bank z)
      (H.bank z) (Inv.bank z) (wave z):=by simp [KT,actualColorKT,row,bank]

end ActualOldFixedPathBorel432
end
end Step17Source.Occupied.Marked
