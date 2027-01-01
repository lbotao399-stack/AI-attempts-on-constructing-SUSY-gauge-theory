import Step05ActualFirstCorrectedVariablePrimitiveLiteralRead432

/-! All nine actual first corrected variable-m primitive banks.
Literal identity matching on full path labels, including free+
grouped sharp endpoint corrections. P1 is independent Vs, M0/Ep/Eh
use W-compatible KT and X transport. No signed-sum shortcut. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open ActualCountablePathReadAgreement432
variable {N M:ℕ+}{Read:Type}{agree:Read→Prop}
variable (L m:ℕ)(hL:0<L)
variable (W W' X X' Vs Vs':Paper.GaugeField N)(Us Us':Paper.GaugeField M)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (rW rX rVs:(Paper.Lattice N×Fin 4)→List Read)
variable (rC:(Paper.Lattice M×Fin 4)→List Read)
variable (hw:∀e,(∀b∈rW e,agree b)→W e=W' e)
variable (hx:∀e,(∀b∈rX e,agree b)→X e=X' e)
variable (hvs:∀e,(∀b∈rVs e,agree b)→Vs e=Vs' e)
variable (hu:∀e,(∀b∈rC e,agree b)→Us e=Us' e)

local notation "Sharp"=>fun z=>actualFirstVariableCorrectedSharpWickDistinctP1 L m hL W X Vs Us cutF cutC η K a rW rX rVs rC z
local notation "Sharp'"=>fun z=>actualFirstVariableCorrectedSharpWickDistinctP1 L m hL W' X' Vs' Us' cutF cutC η K a rW rX rVs rC z
local notation "Flat"=>actualFirstVariableCorrectedWickRaw L m hL (fun _=>1) (fun _=>1) (fun _=>1)
  cutF cutC η K a rW rX rC 0
local notation "KR"=>actualFirstCorrectedKTLiteralRead432 L m hL W W' X X' Us Us'
  cutF cutC η K a rW rX rC hw hx hu
local notation "KL"=>actualFirstCorrectedKTLiteralLabels432 L m hL W W' X X' Us Us'
  cutF cutC η K a rW rX rC hw hx hu
local notation "SL"=>actualFirstVariableSmoothLiteralLabels432 (M:=M) X X' cutF rX 1 a hx L m
local notation "HL"=>actualFirstVariableBandProjectionLiteralLabels432 Us Us' cutC rC L a hu L m hL η K

def actualFirstCorrectedEpLiteralRead432(z:ℂ):=
  let hr:=actualFirstCorrectedEpRawReadAgreement432 (M:=M) L m hL W W' X X' Us Us'
    cutF cutC η K a rW rX rC hx z (KR z)
  actualFirstCorrectedEpSharpReadAgreement432 L m hL W W' X X' Vs Vs' Us Us'
    cutF cutC η K a rW rX rVs rC hx z hr
      (fun i j p=>by
        rw [eq_of_heq ((literal_particleEnd SL (KL z) z).labels i j p)])

def actualFirstCorrectedEhLiteralRead432(z:ℂ):=
  let hr:=actualFirstCorrectedEhRawReadAgreement432 (M:=M) L m hL W W' X X' Us Us'
    cutF cutC η K a rW rX rC hx hu z (KR z)
  actualFirstCorrectedEhSharpReadAgreement432 L m hL W W' X X' Vs Vs' Us Us'
    cutF cutC η K a rW rX rVs rC hx z hr
      (fun i j p=>by
        rw [eq_of_heq ((literal_holeEnd SL (literal_refl _) HL (KL z) z).labels i j p)])

structure ActualFirstCorrectedNineReadAgreement432
    (A B:ActualPhysicalWickPrimitiveBank N M Read) (agree:Read→Prop) where
  Pplus:ActualCountablePathReadAgreement432 A.Pplus B.Pplus agree
  J:ActualCountablePathReadAgreement432 A.J B.J agree
  Pminus:ActualCountablePathReadAgreement432 A.Pminus B.Pminus agree
  P:ActualCountablePathReadAgreement432 A.P B.P agree
  Pc:ActualCountablePathReadAgreement432 A.Pc B.Pc agree
  M0:ActualCountablePathReadAgreement432 A.M0 B.M0 agree
  Mc:ActualCountablePathReadAgreement432 A.Mc B.Mc agree
  Ep:ActualCountablePathReadAgreement432 A.Ep B.Ep agree
  Eh:ActualCountablePathReadAgreement432 A.Eh B.Eh agree

def actualFirstCorrectedSharpNineReadAgreement432(z:ℂ):
    ActualFirstCorrectedNineReadAgreement432 (Sharp z) (Sharp' z) agree where
  Pplus:=refl _
  J:=refl _
  Pminus:=refl _
  P:=actualFirstCorrectedP1ReadAgreement432 L m hL W W' X X' Vs Vs' Us Us'
    cutF cutC η K a rW rX rVs rC hvs z
  Pc:=(refl ActualCountableColorPath.one).add
    ((actualFirstCorrectedP1ReadAgreement432 L m hL W W' X X' Vs Vs' Us Us'
      cutF cutC η K a rW rX rVs rC hvs z).scale (-1))
  M0:=actualFirstCorrectedM0ReadAgreement432 L m hL W W' X X' Vs Vs' Us Us'
    cutF cutC η K a rW rX rVs rC hx z (KR z)
  Mc:=(refl ActualCountableColorPath.one).add
    ((actualFirstCorrectedM0ReadAgreement432 L m hL W W' X X' Vs Vs' Us Us'
      cutF cutC η K a rW rX rVs rC hx z (KR z)).scale (-1))
  Ep:=actualFirstCorrectedEpLiteralRead432 L m hL W W' X X' Vs Vs' Us Us'
    cutF cutC η K a rW rX rVs rC hw hx hu z
  Eh:=actualFirstCorrectedEhLiteralRead432 L m hL W W' X X' Vs Vs' Us Us'
    cutF cutC η K a rW rX rVs rC hw hx hu z

end Step17Source.Occupied.Marked
