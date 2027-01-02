import ActualCrossPrimaryCompressionShapeSquareJan02
import ActualCorrectedSymSharpWickReadJan02
import ActualExplicitRegionalShapeSquareJan02

/-! Actual cross-primary sharp Wick numeric replay. A and C
are the two original physical banks, B and D are the SAME
respective physical banks with proof-only common read maps.
No change in original paths, complete retained physical
reads, held chart, z, or selected output. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
open Step17Source.Occupied.ExplicitStationaryPhysicalReadJan02
open ActualOldColorPathLiftIso432 ActualOldPathShapeSquare432
noncomputable section

section Receiver
variable {I J Read:Type}{A B C D:ActualCountableColorPath I J Read}{agree:Read→Prop}
variable (ab:ActualOldColorPathLiftIso432 A B)(ac:ActualOldColorPathLiftIso432 A C)
variable (cd:ActualOldColorPathLiftIso432 C D)(bd:ActualCountablePathReadAgreement432 B D agree)

theorem actualCrossPrimaryPathNumericJan02
    (hab:ab.SameNumerical)(hcd:cd.SameNumerical)
    (hSquare:ActualOldPathShapeSquare432 ab ac bd.liftIso cd)
    (i:I)(j:J)(p:A.Path i j)
    (hp:∀b∈B.reads i j (ab.shape i j p),agree b):
    A.coeff i j p=C.coeff i j (ac.shape i j p):=by
  have h1:=hab i j p
  have h2:=bd.coefficient i j (ab.shape i j p) hp
  have h3:=hcd i j (ac.shape i j p)
  change _=D.coeff i j (bd.liftIso.shape i j (ab.shape i j p)) at h2
  rw [←hSquare i j p] at h2
  exact h1.trans (h2.trans h3.symm)
end Receiver

variable {N M:ℕ+}{Read:Type}{agree:Read→Prop}
variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (X X' F F' Vs Vs':Paper.GaugeField N)(U U':Paper.GaugeField M)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (rX rX' RX rF rF' RF rV rV' RV:(Paper.Lattice N×Fin 4)→List Read)
variable (rC rC' RC:(Paper.Lattice M×Fin 4)→List Read)
variable (prior:ExplicitGraphState N)
variable (hx:∀e,(∀b∈RX e,agree b)→X e=X' e)
variable (hf:∀e,(∀b∈RF e,agree b)→F e=F' e)
variable (hv:∀e,(∀b∈RV e,agree b)→Vs e=Vs' e)
variable (hc:∀e,(∀b∈RC e,agree b)→U e=U' e)

local notation "G1" => explicitIncomingBank prior s F cutF rF a
local notation "G2" => explicitIncomingBank prior s F cutF RF a
local notation "G3" => explicitIncomingBank prior s F' cutF rF' a
local notation "G4" => explicitIncomingBank prior s F' cutF RF a
local notation "g12" => explicitIncomingLiftIso prior s F F cutF rF RF a
local notation "g13" => explicitIncomingLiftIso prior s F F' cutF rF rF' a
local notation "g24" => explicitIncomingLiftIso prior s F F' cutF RF RF a
local notation "g34" => explicitIncomingLiftIso prior s F' F' cutF rF' RF a
local notation "hGin"=>explicitIncomingBankRead F F' RF hf prior s cutF a

theorem actualCrossCommonGinIsoJan02:hGin.liftIso=g24:=by
  congr 1
  funext i j
  ext p
  exact actualExplicitIncomingReadShapeJan02 cutF a prior s F F' RF hf i j p

local notation "W1" z=>actualCorrectedSymSharpWickExplicitJan02 hs s X F U cutF cutC η K a rX rF rC G1 Vs rV z
local notation "W2" z=>actualCorrectedSymSharpWickExplicitJan02 hs s X F U cutF cutC η K a RX RF RC G2 Vs RV z
local notation "W3" z=>actualCorrectedSymSharpWickExplicitJan02 hs s X' F' U' cutF cutC η K a rX' rF' rC' G3 Vs' rV' z
local notation "W4" z=>actualCorrectedSymSharpWickExplicitJan02 hs s X' F' U' cutF cutC η K a RX RF RC G4 Vs' RV z
local notation "H" z=>actualCorrectedSymActualSharpWickReadJan02 hs s X X' F F' Vs Vs' U U'
  cutF cutC η K a RX RF RV RC hx hf hv hc G2 G4 hGin z
local notation "ep12" z=>actualCorrectedSymParticleBetweenIsoJan02 hs s X X F F U U
  cutF cutC η K a rX RX rF RF rC RC G1 G2 g12 z z
local notation "ep13" z=>actualCorrectedSymParticleBetweenIsoJan02 hs s X X' F F' U U'
  cutF cutC η K a rX rX' rF rF' rC rC' G1 G3 g13 z z
local notation "ep24" z=>actualCorrectedSymParticleBetweenIsoJan02 hs s X X' F F' U U'
  cutF cutC η K a RX RX RF RF RC RC G2 G4 g24 z z
local notation "ep34" z=>actualCorrectedSymParticleBetweenIsoJan02 hs s X' X' F' F' U' U'
  cutF cutC η K a rX' RX rF' RF rC' RC G3 G4 g34 z z
local notation "eh12" z=>actualCorrectedSymHoleBetweenIsoJan02 hs s X X F F U U
  cutF cutC η K a rX RX rF RF rC RC G1 G2 g12 z z
local notation "eh13" z=>actualCorrectedSymHoleBetweenIsoJan02 hs s X X' F F' U U'
  cutF cutC η K a rX rX' rF rF' rC rC' G1 G3 g13 z z
local notation "eh24" z=>actualCorrectedSymHoleBetweenIsoJan02 hs s X X' F F' U U'
  cutF cutC η K a RX RX RF RF RC RC G2 G4 g24 z z
local notation "eh34" z=>actualCorrectedSymHoleBetweenIsoJan02 hs s X' X' F' F' U' U'
  cutF cutC η K a rX' RX rF' RF rC' RC G3 G4 g34 z z
local notation "m12" z=>actualCrossPrimaryInternalIsoJan02 hs s cutF cutC η K a
  X X F F U U rX RX rF RF rC RC G1 G2 g12 z
local notation "p12"=>actualOldHistorySymmetricProjectionIso432 hs Vs Vs cutF η K a rV RV 1
local notation "Ep12" z=>((ActualOldColorPathLiftIso432.add
  ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ ⟨(ep12 z).shape,(ep12 z).lift⟩):
  ActualOldColorPathLiftIso432 (W1 z).Ep (W2 z).Ep)
local notation "Eh12" z=>((ActualOldColorPathLiftIso432.add
  ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ ⟨(eh12 z).shape,(eh12 z).lift⟩):
  ActualOldColorPathLiftIso432 (W1 z).Eh (W2 z).Eh)
local notation "Mc12" z=>(ActualOldColorPathLiftIso432.refl _).add ((m12 z).scale (-1) (-1))
local notation "Pc12"=>(ActualOldColorPathLiftIso432.refl _).add (p12.scale (-1) (-1))
local notation "m13" z=>actualCrossPrimaryInternalIsoJan02 hs s cutF cutC η K a
  X X' F F' U U' rX rX' rF rF' rC rC' G1 G3 g13 z
local notation "p13"=>actualOldHistorySymmetricProjectionIso432 hs Vs Vs' cutF η K a rV rV' 1
local notation "Ep13" z=>((ActualOldColorPathLiftIso432.add
  ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ ⟨(ep13 z).shape,(ep13 z).lift⟩):
  ActualOldColorPathLiftIso432 (W1 z).Ep (W3 z).Ep)
local notation "Eh13" z=>((ActualOldColorPathLiftIso432.add
  ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ ⟨(eh13 z).shape,(eh13 z).lift⟩):
  ActualOldColorPathLiftIso432 (W1 z).Eh (W3 z).Eh)
local notation "Mc13" z=>(ActualOldColorPathLiftIso432.refl _).add ((m13 z).scale (-1) (-1))
local notation "Pc13"=>(ActualOldColorPathLiftIso432.refl _).add (p13.scale (-1) (-1))
local notation "m24" z=>actualCrossPrimaryInternalIsoJan02 hs s cutF cutC η K a
  X X' F F' U U' RX RX RF RF RC RC G2 G4 g24 z
local notation "p24"=>actualOldHistorySymmetricProjectionIso432 hs Vs Vs' cutF η K a RV RV 1
local notation "Ep24" z=>((ActualOldColorPathLiftIso432.add
  ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ ⟨(ep24 z).shape,(ep24 z).lift⟩):
  ActualOldColorPathLiftIso432 (W2 z).Ep (W4 z).Ep)
local notation "Eh24" z=>((ActualOldColorPathLiftIso432.add
  ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ ⟨(eh24 z).shape,(eh24 z).lift⟩):
  ActualOldColorPathLiftIso432 (W2 z).Eh (W4 z).Eh)
local notation "Mc24" z=>(ActualOldColorPathLiftIso432.refl _).add ((m24 z).scale (-1) (-1))
local notation "Pc24"=>(ActualOldColorPathLiftIso432.refl _).add (p24.scale (-1) (-1))
local notation "m34" z=>actualCrossPrimaryInternalIsoJan02 hs s cutF cutC η K a
  X' X' F' F' U' U' rX' RX rF' RF rC' RC G3 G4 g34 z
local notation "p34"=>actualOldHistorySymmetricProjectionIso432 hs Vs' Vs' cutF η K a rV' RV 1
local notation "Ep34" z=>((ActualOldColorPathLiftIso432.add
  ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ ⟨(ep34 z).shape,(ep34 z).lift⟩):
  ActualOldColorPathLiftIso432 (W3 z).Ep (W4 z).Ep)
local notation "Eh34" z=>((ActualOldColorPathLiftIso432.add
  ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ ⟨(eh34 z).shape,(eh34 z).lift⟩):
  ActualOldColorPathLiftIso432 (W3 z).Eh (W4 z).Eh)
local notation "Mc34" z=>(ActualOldColorPathLiftIso432.refl _).add ((m34 z).scale (-1) (-1))
local notation "Pc34"=>(ActualOldColorPathLiftIso432.refl _).add (p34.scale (-1) (-1))

theorem actualCommonReadEpShapeJan02(z:ℂ):
    (H z).Ep.liftIso=Ep24 z:=by
  have hg:=actualCrossCommonGinIsoJan02 s F F' cutF a RF prior hf
  have hr:=actualCorrectedSymParticleReadLiftIsoJan02 hs s X X' F F' U U' cutF cutC η K a
    RX RF RC hx hf hc G2 G4 hGin z
  rw [hg] at hr
  congr 1
  funext i j
  ext p
  cases p with
  | inl p=>rfl
  | inr p=>
    apply congrArg Sum.inr
    simp [actualCorrectedSymActualSharpWickReadJan02,actualCorrectedSymLiteralSharpWickAgreementJan02,
      ActualCountablePathReadAgreement432.liftIso,
      actualOldGroupedEndReadAgreement432,ActualCountablePathReadAgreement432.add,hr]

theorem actualCommonReadEhShapeJan02(z:ℂ):
    (H z).Eh.liftIso=Eh24 z:=by
  have hg:=actualCrossCommonGinIsoJan02 s F F' cutF a RF prior hf
  have hr:=actualCorrectedSymHoleReadLiftIsoJan02 hs s X X' F F' U U' cutF cutC η K a
    RX RF RC hx hf hc G2 G4 hGin z
  rw [hg] at hr
  congr 1
  funext i j
  ext p
  cases p with
  | inl p=>rfl
  | inr p=>
    apply congrArg Sum.inr
    simp [actualCorrectedSymActualSharpWickReadJan02,actualCorrectedSymLiteralSharpWickAgreementJan02,
      ActualCountablePathReadAgreement432.liftIso,
      actualOldGroupedEndReadAgreement432,ActualCountablePathReadAgreement432.add,hr]

/-- Exact actual original sharp Particle coefficient on matched
intrinsic path across different physical primary completions.
Use the genuine complete read predicate at the proof-only
common map; actual raw path and true paired flat kept. -/
theorem actualCrossPrimarySharpEpNumericJan02(z:ℂ)(i j)
    (p:(W1 z).Ep.Path i j)
    (hp:∀b∈(W2 z).Ep.reads i j ((Ep12 z).shape i j p),agree b):
    (W1 z).Ep.coeff i j p=(W3 z).Ep.coeff i j ((Ep13 z).shape i j p):=by
  have hG:=actualExplicitIncomingRegionalSquareJan02 F F F' F' cutF a rF RF rF' RF prior s
  have hu:=actualIncomingGraphReadMetadataJan02 F cutF a rF RF prior s
  have hv':=actualIncomingGraphReadMetadataJan02 F' cutF a rF' RF prior s
  have h12:=actualSharpParticleReadMetadataJan02 hs s X F U cutF cutC η K a
    rX RX rF RF rC RC G1 G2 g12 hu Vs rV RV z
  have h34:=actualSharpParticleReadMetadataJan02 hs s X' F' U' cutF cutC η K a
    rX' RX rF' RF rC' RC G3 G4 g34 hv' Vs' rV' RV z
  have hRaw:=actualCrossPrimaryParticleSquareJan02 hs s X X X' X' F F F' F' U U U' U' cutF cutC η K a rX RX rX' RX rF RF rF' RF rC RC rC' RC G1 G2 G3 G4 g12 g13 g24 g34 hG z
  have hS:ActualOldPathShapeSquare432 (Ep12 z) (Ep13 z) (Ep24 z) (Ep34 z):=by
    intro i j p
    cases p with
    | inl p=>rfl
    | inr p=>exact congrArg Sum.inr (hRaw i j p)
  have hShape:=actualCommonReadEpShapeJan02 hs s X X' F F' Vs Vs' U U'
    cutF cutC η K a RX RF RV RC prior hx hf hv hc z
  rw [←hShape] at hS
  exact actualCrossPrimaryPathNumericJan02 (Ep12 z) (Ep13 z) (Ep34 z) (H z).Ep
    h12 h34 hS i j p hp

/-- Exact actual original sharp Hole coefficient on matched
intrinsic path across different physical primary completions.
Use the genuine complete read predicate at the proof-only
common map; actual raw path and true paired flat kept. -/
theorem actualCrossPrimarySharpEhNumericJan02(z:ℂ)(i j)
    (p:(W1 z).Eh.Path i j)
    (hp:∀b∈(W2 z).Eh.reads i j ((Eh12 z).shape i j p),agree b):
    (W1 z).Eh.coeff i j p=(W3 z).Eh.coeff i j ((Eh13 z).shape i j p):=by
  have hG:=actualExplicitIncomingRegionalSquareJan02 F F F' F' cutF a rF RF rF' RF prior s
  have hu:=actualIncomingGraphReadMetadataJan02 F cutF a rF RF prior s
  have hv':=actualIncomingGraphReadMetadataJan02 F' cutF a rF' RF prior s
  have h12:=actualSharpHoleReadMetadataJan02 hs s X F U cutF cutC η K a
    rX RX rF RF rC RC G1 G2 g12 hu Vs rV RV z
  have h34:=actualSharpHoleReadMetadataJan02 hs s X' F' U' cutF cutC η K a
    rX' RX rF' RF rC' RC G3 G4 g34 hv' Vs' rV' RV z
  have hRaw:=actualCrossPrimaryHoleSquareJan02 hs s X X X' X' F F F' F' U U U' U' cutF cutC η K a rX RX rX' RX rF RF rF' RF rC RC rC' RC G1 G2 G3 G4 g12 g13 g24 g34 hG z
  have hS:ActualOldPathShapeSquare432 (Eh12 z) (Eh13 z) (Eh24 z) (Eh34 z):=by
    intro i j p
    cases p with
    | inl p=>rfl
    | inr p=>exact congrArg Sum.inr (hRaw i j p)
  have hShape:=actualCommonReadEhShapeJan02 hs s X X' F F' Vs Vs' U U'
    cutF cutC η K a RX RF RV RC prior hx hf hv hc z
  rw [←hShape] at hS
  exact actualCrossPrimaryPathNumericJan02 (Eh12 z) (Eh13 z) (Eh34 z) (H z).Eh
    h12 h34 hS i j p hp

theorem actualCommonReadM0ShapeJan02(z:ℂ):
    (H z).M0.liftIso=m24 z:=by
  have hg:=actualCrossCommonGinIsoJan02 s F F' cutF a RF prior hf
  have kt:=actualCorrectedSymKTReadLiftIsoJan02 hs s X X' F F' U U' cutF cutC η K a
    RX RF RC hx hf hc G2 G4 hGin z
  rw [hg] at kt
  have f0:=actualOldHistorySymmetricProjectionReadLiftIso432 hs F F' cutF η K a RF 1 hf
  congr 1
  simp [actualCorrectedSymActualSharpWickReadJan02,actualCorrectedSymLiteralSharpWickAgreementJan02,
    actualCorrectedSymActualRawWickReadJan02,actualCorrectedSymLiteralRawWickAgreementJan02,
    actualBuildPhysicalWickReadAgreement432,ActualCountablePathReadAgreement432.internal,
    actualCorrectedSymLiteralBAgreementJan02,ActualCountablePathReadAgreement432.actualHistoryLiteralStationaryC,
    ActualOldColorPathLiftIso432.stationaryC,actualFirstVariableSmoothReadAgreement432,
    ActualCountablePathReadAgreement432.liftIso,kt,f0,hg,
    actualCrossPrimaryInternalIsoJan02,ActualOldColorPathLiftIso432.internal]

theorem actualCommonReadMcShapeJan02(z:ℂ):
    (H z).Mc.liftIso=Mc24 z:=by
  have hm:=actualCommonReadM0ShapeJan02 hs s X X' F F' Vs Vs' U U'
    cutF cutC η K a RX RF RV RC prior hx hf hv hc z
  change ((ActualOldColorPathLiftIso432.refl _).add (((H z).M0.liftIso).scale (-1) (-1)))=_
  rw [hm]

theorem actualCommonReadPShapeJan02(z:ℂ):
    (H z).P.liftIso=p24:=by
  exact actualOldHistorySymmetricProjectionReadLiftIso432 hs Vs Vs' cutF η K a RV 1 hv

theorem actualCommonReadPcShapeJan02(z:ℂ):
    (H z).Pc.liftIso=Pc24:=by
  change (ActualOldColorPathLiftIso432.refl _).add (((H z).P.liftIso).scale (-1) (-1))=_
  rw [actualCommonReadPShapeJan02]

theorem actualCrossPrimaryM0NumericJan02(z:ℂ)(i j)
    (p:(W1 z).M0.Path i j)
    (hp:∀b∈(W2 z).M0.reads i j ((m12 z).shape i j p),agree b):
    (W1 z).M0.coeff i j p=(W3 z).M0.coeff i j ((m13 z).shape i j p):=by
  have hG:=actualExplicitIncomingRegionalSquareJan02 F F F' F' cutF a rF RF rF' RF prior s
  have hu:=actualIncomingGraphReadMetadataJan02 F cutF a rF RF prior s
  have hv':=actualIncomingGraphReadMetadataJan02 F' cutF a rF' RF prior s
  have h12:=actualInternalReadMetadataJan02 hs s X F U cutF cutC η K a
    rX RX rF RF rC RC G1 G2 g12 hu z
  have h34:=actualInternalReadMetadataJan02 hs s X' F' U' cutF cutC η K a
    rX' RX rF' RF rC' RC G3 G4 g34 hv' z
  have hRaw:=actualCrossPrimaryInternalSquareJan02 hs s X X X' X' F F F' F' U U U' U' cutF cutC η K a rX RX rX' RX rF RF rF' RF rC RC rC' RC G1 G2 G3 G4 g12 g13 g24 g34 hG z
  have hS:=hRaw
  have hShape:=actualCommonReadM0ShapeJan02 hs s X X' F F' Vs Vs' U U'
    cutF cutC η K a RX RF RV RC prior hx hf hv hc z
  rw [←hShape] at hS
  exact actualCrossPrimaryPathNumericJan02 (m12 z) (m13 z) (m34 z) (H z).M0
    h12 h34 hS i j p hp

theorem actualCrossPrimaryMcNumericJan02(z:ℂ)(i j)
    (p:(W1 z).Mc.Path i j)
    (hp:∀b∈(W2 z).Mc.reads i j ((Mc12 z).shape i j p),agree b):
    (W1 z).Mc.coeff i j p=(W3 z).Mc.coeff i j ((Mc13 z).shape i j p):=by
  have hG:=actualExplicitIncomingRegionalSquareJan02 F F F' F' cutF a rF RF rF' RF prior s
  have hu:=actualIncomingGraphReadMetadataJan02 F cutF a rF RF prior s
  have hv':=actualIncomingGraphReadMetadataJan02 F' cutF a rF' RF prior s
  have h12:=actualInternalReadMetadataJan02 hs s X F U cutF cutC η K a
    rX RX rF RF rC RC G1 G2 g12 hu z
  have h34:=actualInternalReadMetadataJan02 hs s X' F' U' cutF cutC η K a
    rX' RX rF' RF rC' RC G3 G4 g34 hv' z
  have hRaw:=actualCrossPrimaryInternalSquareJan02 hs s X X X' X' F F F' F' U U U' U' cutF cutC η K a rX RX rX' RX rF RF rF' RF rC RC rC' RC G1 G2 G3 G4 g12 g13 g24 g34 hG z
  have h12:=numerical_add _ _ (numerical_refl _) (numerical_scale _ h12 (-1))
  have h34:=numerical_add _ _ (numerical_refl _) (numerical_scale _ h34 (-1))
  have hS:=add (refl _) (scale hRaw (-1) (-1) (-1) (-1))
  have hShape:=actualCommonReadMcShapeJan02 hs s X X' F F' Vs Vs' U U'
    cutF cutC η K a RX RF RV RC prior hx hf hv hc z
  rw [←hShape] at hS
  exact actualCrossPrimaryPathNumericJan02 (Mc12 z) (Mc13 z) (Mc34 z) (H z).Mc
    h12 h34 hS i j p hp

theorem actualCrossPrimaryPNumericJan02(z:ℂ)(i j)
    (p:(W1 z).P.Path i j)
    (hp:∀b∈(W2 z).P.reads i j (p12.shape i j p),agree b):
    (W1 z).P.coeff i j p=(W3 z).P.coeff i j (p13.shape i j p):=by
  have h12:=actualHistoryProjectionReadMetadataJan02 hs Vs cutF η K a rV RV 1
  have h34:=actualHistoryProjectionReadMetadataJan02 hs Vs' cutF η K a rV' RV 1
  have hRaw:=actualExplicitProjectionRegionalSquareJan02 hs Vs Vs Vs' Vs' cutF η K a rV RV rV' RV 1
  have hS:=hRaw
  have hShape:=actualCommonReadPShapeJan02 hs s X X' F F' Vs Vs' U U'
    cutF cutC η K a RX RF RV RC prior hx hf hv hc z
  rw [←hShape] at hS
  exact actualCrossPrimaryPathNumericJan02 p12 p13 p34 (H z).P
    h12 h34 hS i j p hp

theorem actualCrossPrimaryPcNumericJan02(z:ℂ)(i j)
    (p:(W1 z).Pc.Path i j)
    (hp:∀b∈(W2 z).Pc.reads i j (Pc12.shape i j p),agree b):
    (W1 z).Pc.coeff i j p=(W3 z).Pc.coeff i j (Pc13.shape i j p):=by
  have h12:=actualHistoryProjectionReadMetadataJan02 hs Vs cutF η K a rV RV 1
  have h34:=actualHistoryProjectionReadMetadataJan02 hs Vs' cutF η K a rV' RV 1
  have hRaw:=actualExplicitProjectionRegionalSquareJan02 hs Vs Vs Vs' Vs' cutF η K a rV RV rV' RV 1
  have h12:=numerical_add _ _ (numerical_refl _) (numerical_scale _ h12 (-1))
  have h34:=numerical_add _ _ (numerical_refl _) (numerical_scale _ h34 (-1))
  have hS:=add (refl _) (scale hRaw (-1) (-1) (-1) (-1))
  have hShape:=actualCommonReadPcShapeJan02 hs s X X' F F' Vs Vs' U U'
    cutF cutC η K a RX RF RV RC prior hx hf hv hc z
  rw [←hShape] at hS
  exact actualCrossPrimaryPathNumericJan02 Pc12 Pc13 Pc34 (H z).Pc
    h12 h34 hS i j p hp

end
end Step17Source.Occupied.Marked
