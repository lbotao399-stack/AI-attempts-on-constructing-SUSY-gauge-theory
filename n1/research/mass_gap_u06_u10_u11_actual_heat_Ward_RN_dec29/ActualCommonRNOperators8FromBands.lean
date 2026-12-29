import XuGap.ActualCommonRNWardGraph
import XuGap.ActualCommonRNU18Registry
import XuGap.ActualOperators8Catalogue
noncomputable section
open Set
namespace XuGap
variable {H W L:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
  {S:JointSpectrum H} (G:ActualRNU18Registry S W L)
  (qLabel barLabel:Fin 2→Bool×W→Bool×W)
  (qParity:∀ i a,G.F.parity (qLabel i a)= !G.F.parity a)
  (barParity:∀ i a,G.F.parity (barLabel i a)= !G.F.parity a)
  (hQ:∀ i a (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→∀ k (v:H),
    gradedDiff (G.Q i).act (G.F.forward a f).act (G.F.parity a) ⟨S.resolution.band k v,S.resolution.band_smooth k v⟩=
    (G.F.forward (qLabel i a) f).act ⟨S.resolution.band k v,S.resolution.band_smooth k v⟩)
  (hB:∀ i a (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→∀ k (v:H),
    gradedDiff (G.B i).act (G.F.forward a f).act (G.F.parity a) ⟨S.resolution.band k v,S.resolution.band_smooth k v⟩=
    (G.F.forward (barLabel i a) f).act ⟨S.resolution.band k v,S.resolution.band_smooth k v⟩)

/-- Actual local Operators(8) catalogue from the literal original
finite-band Ward rows on the SAME U1 selected registry. No separate
fully typed K/global Ward or arbitrary E4 sector is input. The source
of the finite rows is original heat Ward plus exact RN product limit. -/
def actualRNSelectedOperators8 : ActualOperators8Labels G.sector.fields where
  qLabel:=qLabel
  barLabel:=barLabel
  qParity:=qParity
  barParity:=barParity
  qIdentity i a f hf:=actualRNWardGraph_fromBands (G.Q i) (G.F.forward a f) (G.F.forward (qLabel i a) f) (G.F.parity a) (hQ i a f hf)
  barIdentity i a f hf:=actualRNWardGraph_fromBands (G.B i) (G.F.forward a f) (G.F.forward (barLabel i a) f) (G.F.parity a) (hB i a f hf)

#print axioms XuGap.actualRNSelectedOperators8
end XuGap
