import ActualHardTwoParityCellSymbol432
import ActualOrdinaryPositiveRowsSymbol432

/-! Actual hard-two strong joint-defect positive rows (packet145),
constructed from actual parity-cell relative Schur and typed analytic
Laurent lifts. No hard noise, no arbitrary primitive F/B/B_h or
matrix root witness. Full physical analytic closure/positivity
proof and strict replay still source obligations. Source only. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

abbrev HardFineTwo:=HardFineFace 2
abbrev HardFineThree:=HardFineFace 3
abbrev HardFineDoubled:=HardFineTwo⊕HardFineTwo

/-- Complete typed exterior embedding at actual degrees r,s. -/
def histEmbedExteriorMatrix (r s:ℕ)
    (A:HistMomentum→Matrix (HistFace r) (HistFace s) ℂ):HistTensorSymbol:=
  fun p I J=>if hi:I.card=r then if hj:J.card=s then A p ⟨I,hi⟩ ⟨J,hj⟩
    else 0 else 0

def actualHardDeltaMetric (p:HistMomentum):Matrix HistTwo HistTwo ℂ:=
  hardAltMetric p-actualRegularHsymbol actualHardTwoPoleSplit p

/-- One-Bianchi primitive. Input Δ from actual hard joint Schur,
d1* Δ d1=0 and Δ(0)=0 needed for degree-zero lift. Formula:
B=E_s i_t Δ, C=E_s i_t B, D=E_t C, B'=B-i_s D,
A=E_t B', E=E_t(Δ-i_s A), F=(E+A*)/2. -/
def actualHardOneBianchiRawPrimitive (p:HistMomentum):Matrix HistThree HistTwo ℂ:=
  let Δ:=histEmbedExteriorMatrix 2 2 actualHardDeltaMetric
  let B:=histLiftSource 1 (histContractTarget (-1) Δ)
  let C:=histLiftSource 1 (histContractTarget (-1) B)
  let D:=histLiftTarget (-1) C
  let B':HistTensorSymbol:=fun p I J=>B p I J-histContractSource 1 D p I J
  let A:=histLiftTarget (-1) B'
  let residue:HistTensorSymbol:=fun p I J=>Δ p I J-histContractSource 1 A p I J
  let E:=histLiftTarget (-1) residue
  fun I J=>(E p I.val J.val+A (-p) J.val I.val)/2

def histRectOrdinaryRealSym {I J:Type}(F:HistMomentum→Matrix I J ℂ)
    (p:HistMomentum):Matrix I J ℂ:=
  (1/2:ℂ) • (F p+(F (fun i=>-star (p i))).map star)

def histRectSignedAverage (r s:ℕ)(F:HistMomentum→Matrix (HistFace r) (HistFace s) ℂ)
    (p:HistMomentum):Matrix (HistFace r) (HistFace s) ℂ:=
  (1/384:ℂ) • ∑σ:HistSignedCoord,
    (histCohomologicalAction r σ p)⁻¹*F (histSignedMomentum σ p)*
      histCohomologicalAction s σ p

def actualHardOneBianchiPrimitive (p:HistMomentum):Matrix HistThree HistTwo ℂ:=
  histRectSignedAverage 3 2 (histRectOrdinaryRealSym actualHardOneBianchiRawPrimitive) p

def actualHardLprime (p:HistMomentum):Matrix HardFineTwo HistTwo ℂ:=
  hardLsymbol p-hardLsymbol p*(hardAltMetric p)⁻¹*
    (actualHardOneBianchiPrimitive (-p))ᵀ*histDnext 2 p

def actualHardAdjustedDefect (p:HistMomentum):Matrix HistTwo HistTwo ℂ:=
  (actualHardLprime (-p))ᵀ*actualHardLprime p-
    actualRegularHsymbol actualHardTwoPoleSplit p

def actualHardB (p:HistMomentum):Matrix HistThree HistThree ℂ:=
  histSignedSymmetricAverage 3
    (histHermitianSym (histOrdinaryRealSym (histDoubleBianchiLift actualHardAdjustedDefect))) p

def actualHardFineMixedCurl (p:HistMomentum):Matrix HardFineThree HistTwo ℂ:=
  hardFineDnext 2 p*actualHardLprime p

/-- Right/source exterior lift with passive actual fine parity and
three-face output labels, not an independently supplied B_h. -/
def actualHardBhRaw (p:HistMomentum):Matrix HardFineThree HistThree ℂ:=
  fun row J=>histExteriorLift 1 4
     (fun p' I=>if hI:I.card=2 then actualHardFineMixedCurl p' row ⟨I,hI⟩ else 0)
     p J.val

/-- Actual fine parity geometric signed action at hard cell center.
A reflected occupied axis toggles parity, shifts coarse cell by -1,
and carries the negative face orientation. A transverse reflection
keeps parity and shifts coarse cell by minus its parity. Axis
permutation includes the sorted exterior inversion sign. -/
def hardFineSignedResidue (σ:HistSignedCoord)(I:Finset (Fin 4))(ε:HardResidue):HardResidue:=
  fun j=>let i:=σ.1.symm j
    if σ.2 i && decide (i∈I) then
      if ε i=0 then 1 else 0
    else ε i

def hardFineSignedPhase (σ:HistSignedCoord)(p:HistMomentum)
    (I:Finset (Fin 4))(ε:HardResidue):ℂ:=
  (-1:ℂ)^(∑i∈I,∑j∈I,if i<j ∧ σ.1 j<σ.1 i then (1:ℕ) else 0)*
    (∏i∈I,histAxisSign σ i)*
    Complex.exp (-Complex.I*(∑i:Fin 4,if σ.2 i then
      if i∈I then p i else ((ε i).val:ℂ)*p i else 0))

def hardFineCohomologicalAction (r:ℕ)(σ:HistSignedCoord)(p:HistMomentum):
    Matrix (HardFineFace r) (HardFineFace r) ℂ:=
  fun J I=>if J.2.val=I.2.val.image σ.1 ∧
      J.1=hardFineSignedResidue σ I.2.val I.1
    then hardFineSignedPhase σ p I.2.val I.1 else 0

/-- The actual mixed rectangular signed projection of the right
primitive. Its factorization survives by true mixed d/Q/E covariance;
the right action is coarse and the left action is physical fine parity.
No arbitrary new primitive in Λ. -/
def actualHardBh (p:HistMomentum):Matrix HardFineThree HistThree ℂ:=
  (1/384:ℂ) • ∑σ:HistSignedCoord,
    (hardFineCohomologicalAction 3 σ p)⁻¹*
    histRectOrdinaryRealSym actualHardBhRaw (histSignedMomentum σ p)*
    histCohomologicalAction 3 σ p

structure ActualHardRowConstants where
  σfine:ℝ
  σhard:ℝ
  cdfine:ℝ
  cdhard:ℝ
  fineRoot:ActualRootBounds
  hardRoot:ActualRootBounds
  lambdaRoot:ActualRootBounds

/-- Fixed σhard chosen from actual sup||B||, sup||Bh|| and σfine:
Λ≥I on real p. Native positivity proof not inferred from lift alone. -/
def actualHardLambda (c:ActualHardRowConstants)(p:HistMomentum):Matrix HistThree HistThree ℂ:=
  (c.σhard:ℂ) • (1:Matrix HistThree HistThree ℂ)-actualHardB p-
    (c.σfine:ℂ) • ((actualHardBh (-p))ᵀ*actualHardBh p)

def actualHardT (p:HistMomentum):Matrix HardFineTwo HistTwo ℂ:=
  actualHardLprime p*(actualRegularHsymbol actualHardTwoPoleSplit p)⁻¹

def actualHardFineHinv (c:ActualHardRowConstants)(p:HistMomentum):Matrix HardFineTwo HardFineTwo ℂ:=
  1+(c.σfine:ℂ) • ((hardFineDnext 2 (-p))ᵀ*hardFineDnext 2 p)

def actualHardFineEllCell (c:ActualHardRowConstants)(p:HistMomentum):
    Matrix HardFineTwo HardFineTwo ℂ:=
  actualPositiveContourRoot c.fineRoot.lower c.fineRoot.upper
    (fun p'=>(actualHardFineHinv c p')⁻¹-
      (c.cdfine:ℂ) • (1:Matrix HardFineTwo HardFineTwo ℂ)) p

def actualHardFineJ (c:ActualHardRowConstants)(p:HistMomentum):
    Matrix HardFineDoubled HardFineTwo ℂ:=
  fun row col=>match row with
  | .inl a=>if a=col then (Real.sqrt c.cdfine:ℂ) else 0
  | .inr a=>actualHardFineEllCell c p a col

def actualHardJ (c:ActualHardRowConstants)(p:HistMomentum):Matrix HistDoubledTwo HistTwo ℂ:=
  actualJSymbol actualHardTwoPoleSplit c.σhard c.cdhard c.hardRoot p

def actualHardM (c:ActualHardRowConstants)(p:HistMomentum):Matrix HardFineDoubled HistDoubledTwo ℂ:=
  actualHardFineJ c p*actualHardFineHinv c p*actualHardT p*(actualHardJ c (-p))ᵀ

def actualHardPj (c:ActualHardRowConstants)(p:HistMomentum):Matrix HistDoubledTwo HistDoubledTwo ℂ:=
  actualHardJ c p*actualModifiedHinv actualHardTwoPoleSplit c.σhard p*(actualHardJ c (-p))ᵀ

def actualHardNbottom (c:ActualHardRowConstants)(p:HistMomentum):Matrix HistThree HistDoubledTwo ℂ:=
  actualPositiveContourRoot c.lambdaRoot.lower c.lambdaRoot.upper
    (actualHardLambda c) p*histDnext 2 p*
    (actualRegularHsymbol actualHardTwoPoleSplit p)⁻¹*(actualHardJ c (-p))ᵀ

def actualHardN (c:ActualHardRowConstants)(p:HistMomentum):Matrix HistComplement HistDoubledTwo ℂ:=
  fun row col=>match row with
  | .inl a=>(1-actualHardPj c p) a col
  | .inr a=>actualHardNbottom c p a col

/-- Bare fine same-level physical ell symbol (Wilson H=I), equal
by actual parity-cell Fourier functional calculus to fine ell cell
above. This physical same-level coefficient is used for raw U and
copied Ubar reads alike, on the actual fine gauge lattice. -/
def actualHardFineEllPhysical (c:ActualHardRowConstants)(p:HistMomentum):Matrix HistTwo HistTwo ℂ:=
  actualPositiveContourRoot c.fineRoot.lower c.fineRoot.upper
    (fun p'=>(1+(c.σfine:ℂ) • (histDnextStar 2 p'*histDnext 2 p'))⁻¹-
      (c.cdfine:ℂ) • (1:Matrix HistTwo HistTwo ℂ)) p

end Step17Source.Occupied.HardTwo
