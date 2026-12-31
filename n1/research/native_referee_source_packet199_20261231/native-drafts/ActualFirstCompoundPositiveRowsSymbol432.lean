import ActualHardTwoPositiveRowsSymbol432

/-! Literal first hard2 followed by ordinary soft positive row
composition. The hard MID output metric/embedding and the soft
MID input are definitionally SAME. Hard residual N_h M_sf retains
every MID residue and complement type; no collapsed row, no
invented hard noise, no extra physical counting factor. Source only. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix

structure ActualFirstSoftConstants where
  σout:ℝ
  cdout:ℝ
  γ3:ℝ
  outRoot:ActualRootBounds
  complementRoot:ActualRootBounds

/-- Same hard output J_h and soft input J_f, by construction. -/
def actualFirstSoftRowConstants (h:ActualHardRowConstants)(s:ActualFirstSoftConstants):
    ActualOrdinaryRowConstants where
  σfine:=h.σhard
  σout:=s.σout
  cdfine:=h.cdhard
  cdout:=s.cdout
  γ3:=s.γ3
  fineRoot:=h.hardRoot
  outRoot:=s.outRoot
  complementRoot:=s.complementRoot

abbrev MidResidue (L:ℕ):=Fin 4→Fin L
abbrev FirstFineRow (L:ℕ):=(MidResidue L×HardResidue)×HistDoubledTwo
abbrev FirstMidComplementRow (L:ℕ):=MidResidue L×HistComplement
abbrev FirstComplementRow (L:ℕ):=FirstMidComplementRow L⊕HistComplement

def actualCenteredMidResidue (L:ℕ)(r:MidResidue L):LiftVector:=
  fun μ=>((r μ).val:ℤ)-(((L-1)/2:ℕ):ℤ)

/-- Actual final fine x=2(Ly+r)+1+ε; this is the hard parity row
for the given fine type and stored ε residue. -/
def actualHardFineRowAt (ε:HardResidue)(a:HistDoubledTwo):HardFineDoubled:=
  match a with
  | .inl I=>.inl (ε,I)
  | .inr I=>.inr (ε,I)

def actualFirstMfAlias (h:ActualHardRowConstants)(s:ActualFirstSoftConstants)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)(l:HistAlias step.L):
    Matrix HardFineDoubled HistDoubledTwo ℂ:=
  actualHardM h (histAliasMomentum step.L p l)*
    actualOrdinaryMf actualHardTwoPoleSplit step (actualFirstSoftRowConstants h s) p l

def actualFirstNhAlias (h:ActualHardRowConstants)(s:ActualFirstSoftConstants)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)(l:HistAlias step.L):
    Matrix HistComplement HistDoubledTwo ℂ:=
  actualHardN h (histAliasMomentum step.L p l)*
    actualOrdinaryMf actualHardTwoPoleSplit step (actualFirstSoftRowConstants h s) p l

def actualFirstMidCellPhase (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (l:HistAlias step.L)(r:MidResidue step.L):ℂ:=
  Complex.exp (Complex.I*(∑i,histAliasMomentum step.L p l i*
    (actualCenteredMidResidue step.L r i:ℂ)))

/-- Physical first composite M_f cell symbol: hard parity matrix
already uses 16-cell counting. Only ordinary alias residue
inversion here, no new 16 or L^4 multiplier. -/
def actualFirstCompoundMfCell (h:ActualHardRowConstants)(s:ActualFirstSoftConstants)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum):Matrix (FirstFineRow step.L) HistDoubledTwo ℂ:=
  fun row col=>∑l:HistAlias step.L,
    actualFirstMidCellPhase step p l row.1.1*
      actualFirstMfAlias h s step p l (actualHardFineRowAt row.1.2 row.2) col

def actualFirstCompoundNhCell (h:ActualHardRowConstants)(s:ActualFirstSoftConstants)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum):Matrix (FirstMidComplementRow step.L) HistDoubledTwo ℂ:=
  fun row col=>∑l:HistAlias step.L,
    actualFirstMidCellPhase step p l row.1*actualFirstNhAlias h s step p l row.2 col

def actualFirstCompoundNCell (h:ActualHardRowConstants)(s:ActualFirstSoftConstants)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum):Matrix (FirstComplementRow step.L) HistDoubledTwo ℂ:=
  fun row col=>match row with
  | .inl a=>actualFirstCompoundNhCell h s step p a col
  | .inr a=>actualOrdinaryN actualHardTwoPoleSplit step (actualFirstSoftRowConstants h s) p a col

def actualFirstCompoundMn (h:ActualHardRowConstants)(s:ActualFirstSoftConstants)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum):Matrix (Fin 4) HistDoubledTwo ℂ:=
  actualOrdinaryMn actualHardTwoPoleSplit step (actualFirstSoftRowConstants h s) p

/-- Exact hard+soft alias Gram composition algebra, at the actual
matrix symbols. Premise is the actual hard strong identity, not
a norm identity of transported/truncated rows. -/
theorem actualFirstAliasGramFromHard
    (h:ActualHardRowConstants)(s:ActualFirstSoftConstants)(step:ActualOrdinaryHistoryStep)
    (p:HistMomentum)(l:HistAlias step.L)
    (hh:let k:=histAliasMomentum step.L p l
      (actualHardM h (-k))ᵀ*actualHardM h k+
      (actualHardN h (-k))ᵀ*actualHardN h k=1):
    let k:=histAliasMomentum step.L p l
    let S:=actualOrdinaryMf actualHardTwoPoleSplit step (actualFirstSoftRowConstants h s) p l
    let Sstar:=(actualOrdinaryMf actualHardTwoPoleSplit step (actualFirstSoftRowConstants h s)
      (-p) (actualOrdinaryNegativeAlias step l))ᵀ
    Sstar*(actualHardM h (-k))ᵀ*actualFirstMfAlias h s step p l+
      Sstar*(actualHardN h (-k))ᵀ*actualFirstNhAlias h s step p l=Sstar*S:=by
  dsimp only
  unfold actualFirstMfAlias actualFirstNhAlias
  calc
    _=(actualOrdinaryMf actualHardTwoPoleSplit step (actualFirstSoftRowConstants h s)
        (-p) (actualOrdinaryNegativeAlias step l))ᵀ*
      (((actualHardM h (-(histAliasMomentum step.L p l)))ᵀ*
        actualHardM h (histAliasMomentum step.L p l)+
        (actualHardN h (-(histAliasMomentum step.L p l)))ᵀ*
        actualHardN h (histAliasMomentum step.L p l))*
        actualOrdinaryMf actualHardTwoPoleSplit step (actualFirstSoftRowConstants h s) p l):=by
      simp only [Matrix.add_mul,Matrix.mul_add,Matrix.mul_assoc]
    _=_:=by rw [hh,Matrix.one_mul]

/-- Actual mixed first fine physical path coefficient (Ubar copied),
retaining physical MID and hard residues in row type. The path
source must provide the true lifted physical root/endpoint/stride. -/
def actualFirstMfPhysicalPath {n:ℕ}[NeZero n]
    (h:ActualHardRowConstants)(s:ActualFirstSoftConstants)(step:ActualOrdinaryHistoryStep)
    (z:LiftVector)(Ubar:Config n)(R:ℕ)(x:Site n)(route:List XuGap.ActualNativeSignedRootedPredictor851.Step)
   (a:FirstFineRow step.L)(b:HistDoubledTwo)
    (ca cb:Fin 3):ℝ:=
  actualPrescribedGaugePathCoefficient
    (restrictActualRealMomentum (actualFirstCompoundMfCell h s step)) z Ubar R x route a b ca cb

/-- Same actual MID residual row (N_h M_sf) physical copied
fine path, with distinct real MID root for every residue. -/
def actualFirstNhPhysicalPath {n:ℕ}[NeZero n]
    (h:ActualHardRowConstants)(s:ActualFirstSoftConstants)(step:ActualOrdinaryHistoryStep)
    (z:LiftVector)(Ubar:Config n)(R:ℕ)(x:Site n)
    (route:List XuGap.ActualNativeSignedRootedPredictor851.Step)
    (a:FirstMidComplementRow step.L)(b:HistDoubledTwo)(ca cb:Fin 3):ℝ:=
  actualPrescribedGaugePathCoefficient
    (restrictActualRealMomentum (actualFirstCompoundNhCell h s step)) z Ubar R x route a b ca cb

end Step17Source.Occupied.HardTwo
