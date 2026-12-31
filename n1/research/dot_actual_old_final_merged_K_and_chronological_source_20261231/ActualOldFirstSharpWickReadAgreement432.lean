import ActualOldFirstVariableWholeCompressionRead432
import ActualFiniteColorCommonChartPath432
import ActualOldCenteredSlotFiniteWick432

/-! Complete same-X distinct P1 primitive relation on the exact
nine actual physical bank fields. The sharp correction uses
the literal fixed flat endpoints, and the finite common-chart
resolver keeps the ORIGINAL selected path type. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open OriginalActualCompletePathMatrix948
open ActualCountablePathReadAgreement432
noncomputable section
variable {N M:ℕ+}{Read:Type}

/-- Exact same primitive fields that the actual nine-bank
physical Wick constructor supplies. -/
structure ActualPhysicalWickReadAgreement432
    (W W':ActualPhysicalWickPrimitiveBank N M Read)(agree:Read→Prop) where
  plus:ActualCountablePathReadAgreement432 W.Pplus W'.Pplus agree
  J:ActualCountablePathReadAgreement432 W.J W'.J agree
  minus:ActualCountablePathReadAgreement432 W.Pminus W'.Pminus agree
  P:ActualCountablePathReadAgreement432 W.P W'.P agree
  Pc:ActualCountablePathReadAgreement432 W.Pc W'.Pc agree
  M0:ActualCountablePathReadAgreement432 W.M0 W'.M0 agree
  Mc:ActualCountablePathReadAgreement432 W.Mc W'.Mc agree
  Ep:ActualCountablePathReadAgreement432 W.Ep W'.Ep agree
  Eh:ActualCountablePathReadAgreement432 W.Eh W'.Eh agree

variable {agree:Read→Prop}
variable {S S':ActualCountableColorPath (SpinSite N) (SpinSite M) Read}
variable {P P' B B':ActualCountableColorPath (SpinSite N) (SpinSite N) Read}
variable {H H':ActualCountableColorPath (SpinSite M) (SpinSite M) Read}
variable {KT KT':ActualCountableColorPath (SpinSite N⊕SpinSite M) (SpinCompression N M) Read}

/-- Direct actual literal physical bank, one internal M0 and
its complementary Mc, fixed basis P+/P−/J, no second inverse. -/
def actualBuildPhysicalWickReadAgreement432
    (hs:ActualCountablePathReadAgreement432 S S' agree)
    (hb:ActualCountablePathReadAgreement432 B B' agree)
    (hp:ActualCountablePathReadAgreement432 P P' agree)
    (hh:ActualCountablePathReadAgreement432 H H' agree)
    (hk:ActualCountablePathReadAgreement432 KT KT' agree)(z:ℂ):
    ActualPhysicalWickReadAgreement432 (actualBuildPhysicalWickPrimitives S B P H KT z)
      (actualBuildPhysicalWickPrimitives S' B' P' H' KT' z) agree:=
  let hm:=internal hs hb hk z
  ⟨refl _,refl _,refl _,hp,(refl _).add (hp.scale (-1)),
    hm,(refl _).add (hm.scale (-1)),particleEnd hs hk z,holeEnd hs hb hh hk z⟩

variable (L m:ℕ)(hL:0<L)
variable (X X' Vstar Vstar':Paper.GaugeField N)(U U':Paper.GaugeField M)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η Kc a:ℝ)
variable (rX rVs:(Paper.Lattice N×Fin 4)→List Read)
variable (rC:(Paper.Lattice M×Fin 4)→List Read)
variable (hx:∀e,(∀b∈rX e,agree b)→X e=X' e)
variable (hvs:∀e,(∀b∈rVs e,agree b)→Vstar e=Vstar' e)
variable (hu:∀e,(∀b∈rC e,agree b)→U e=U' e)

def actualOldFirstVariableRawWickAgreement432(z:ℂ)
    (hKT:ActualCountablePathReadAgreement432
      (actualFirstVariableKT L m hL X U cutF cutC η Kc a rX rC z)
      (actualFirstVariableKT L m hL X' U' cutF cutC η Kc a rX rC z) agree):
    ActualPhysicalWickReadAgreement432
      (actualFirstVariableWickRaw L m hL X U cutF cutC η Kc a rX rC z)
      (actualFirstVariableWickRaw L m hL X' U' cutF cutC η Kc a rX rC z) agree:=
  actualBuildPhysicalWickReadAgreement432
    (actualFirstVariableSmoothReadAgreement432 X X' cutF rX 1 a hx L m)
    (refl ActualCountableColorPath.one)
    (actualOldBareColorProjectionReadAgreement432 X X' cutF rX 1 a hx)
    (actualFirstVariableBandProjectionReadAgreement432 U U' cutC rC L a hu L m hL η Kc)
    hKT z

/-- Final exact sharp old first source. P1 is changed only in
P and Pc, separate from compression P0. The explicit flat label
receipts are supplied by the actual fixed geometry label
recursion; all raw numerical fields remain their original bank. -/
def actualOldFirstSharpWickAgreement432(z:ℂ)
    (hraw:ActualPhysicalWickReadAgreement432
      (actualFirstVariableWickRaw L m hL X U cutF cutC η Kc a rX rC z)
      (actualFirstVariableWickRaw L m hL X' U' cutF cutC η Kc a rX rC z) agree)
    (hEp:let W0:=actualFirstVariableWickRaw L m hL (fun _=>1) (fun _=>1)
        cutF cutC η Kc a rX rC 0
      ∀i j p,W0.Ep.coeff i j p=W0.Ep.coeff i j (hraw.Ep.shape i j p))
    (hEh:let W0:=actualFirstVariableWickRaw L m hL (fun _=>1) (fun _=>1)
        cutF cutC η Kc a rX rC 0
      ∀i j p,W0.Eh.coeff i j p=W0.Eh.coeff i j (hraw.Eh.shape i j p)):
    ActualPhysicalWickReadAgreement432
      (actualFirstVariableSharpWickDistinctP1 L m hL X Vstar U cutF cutC η Kc a rX rVs rC z)
      (actualFirstVariableSharpWickDistinctP1 L m hL X' Vstar' U' cutF cutC η Kc a rX rVs rC z) agree:=by
  let hp:=actualOldBareColorProjectionReadAgreement432 Vstar Vstar' cutF rVs 1 a hvs
  let W0:=actualFirstVariableWickRaw L m hL (fun _=>1) (fun _=>1)
    cutF cutC η Kc a rX rC 0
  unfold actualFirstVariableSharpWickDistinctP1
  refine ⟨hraw.plus,hraw.J,hraw.minus,hp,(refl _).add (hp.scale (-1)),
    hraw.M0,hraw.Mc,?_,?_⟩
  · exact (actualFirstVariableParticleReadAgreement432 X X' cutF rX a hx L m hL).add
      (actualOldGroupedEndReadAgreement432 _ _ W0.Ep W0.Ep
        (fun _ _=>Equiv.refl _) (fun _ _=>Equiv.refl _)
        (fun i=>actualSmoothRoot L i.1) X X' rX a agree hraw.Ep hEp hx)
  · exact (actualFirstVariableHoleReadAgreement432 X X' cutF rX a hx L m hL).add
      (actualOldGroupedEndReadAgreement432 _ _ W0.Eh W0.Eh
        (fun _ _=>Equiv.refl _) (fun _ _=>Equiv.refl _)
        Prod.fst X X' rX a agree hraw.Eh hEh hx)

end
end Step17Source.Occupied.Marked
