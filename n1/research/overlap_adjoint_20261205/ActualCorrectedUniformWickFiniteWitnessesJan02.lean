import ActualCorrectedCompactAllLeavesReplayJan02

/-! Actual master UniformWickBounds constituent witnesses:
one explicit finite real price for each original transported
physical label. No summability or small grouped cap inferred
from these single-label witnesses. Native replay pending. -/
namespace Step17Source.Occupied.Marked
noncomputable section
open Step17Source.Occupied.HardTwo
open Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
open ActualColorLabelMajorantJan02
open scoped Matrix Matrix.Norms.L2Operator
variable {N M:ℕ+}{Read Z:Type}
variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (X F Vs:Z→Paper.GaugeField N)(W:Z→Paper.GaugeField M)(z0:Z)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (rX rF rVs:(Paper.Lattice N×Fin 4)→List Read)
variable (rC:(Paper.Lattice M×Fin 4)→List Read)
variable (prior:ExplicitGraphState N)(ω:ℂ)(hη:0<η)(hK:0<K)
local notation "G" z=>explicitIncomingBank prior s (F z) cutF rF a
local notation "uG" z=>explicitIncomingLiftIso prior s (F z0) (F z) cutF rF rF a
local notation "C" z=>actualCorrectedCompactLeavesJan02 hs s (X z) (F z) (Vs z) (W z)
  cutF cutC η K a rX rF rVs rC prior ω hη hK
local notation "S" z=>actualOldHistoryCurrentS432 s (X z) cutF a rX
local notation "A" z=>actualOldHistoryCellCorrectorBank432 (M:=M) hs s 0 (X z) cutF rX a
local notation "E" z=>actualCorrectedSymCompressionResidualExplicitIsoJan02 hs s (X z) (F z) (W z)
  cutF cutC η K a rX rF rC (G z) ω 0
local notation "freeEp" z=>actualOldHistoryFreeParticleEndBank432 hs s (X z) cutF rX a
local notation "freeEh" z=>actualOldHistoryFreeHoleEndBank432 hs s (X z) cutF rX a
local notation "raw" z=>actualCorrectedSymWickRawExplicitJan02 hs s (X z) (F z) (W z)
  cutF cutC η K a rX rF rC (G z) ω
local notation "flat" z=>actualCorrectedSymWickRawExplicitJan02 hs s (fun _=>1) (fun _=>1) (fun _=>1)
  cutF cutC η K a rX rF rC ((G z).scale 0) 0
local notation "pairEp" z=>actualCorrectedSymParticleBetweenIsoJan02 hs s
  (X z) (fun _=>1) (F z) (fun _=>1) (W z) (fun _=>1)
  cutF cutC η K a rX rX rF rF rC rC (G z) ((G z).scale 0) ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ ω 0
local notation "pairEh" z=>actualCorrectedSymHoleBetweenIsoJan02 hs s
  (X z) (fun _=>1) (F z) (fun _=>1) (W z) (fun _=>1)
  cutF cutC η K a rX rX rF rF rC rC (G z) ((G z).scale 0) ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ ω 0
local notation "ep" z=>actualGroupedEndDifference (raw z).Ep (flat z).Ep (pairEp z).shape
  (fun i=>actualSmoothRoot s.L i.1) (X z) rX a
local notation "eh" z=>actualGroupedEndDifference (raw z).Eh (flat z).Eh (pairEh z).shape
  Prod.fst (X z) rX a
local notation "uE" z=>actualCorrectedSymCompressionResidualBetweenIsoJan02 hs s (X z0) (X z) (F z0) (F z) (W z0) (W z)
  cutF cutC η K a rX rX rF rF rC rC (G z0) (G z) (uG z) ω ω 0 0
local notation "uEp" z=>actualCorrectedSymParticleBetweenIsoJan02 hs s (X z0) (X z) (F z0) (F z) (W z0) (W z)
  cutF cutC η K a rX rX rF rF rC rC (G z0) (G z) (uG z) ω ω
local notation "uEh" z=>actualCorrectedSymHoleBetweenIsoJan02 hs s (X z0) (X z) (F z0) (F z) (W z0) (W z)
  cutF cutC η K a rX rX rF rF rC rC (G z0) (G z) (uG z) ω ω

theorem actualCompactSFiniteWitnessJan02 (i:SpinSite N)(j:SpinSite M)(p:(S z0).Path i j):
    ∃b:ℝ,∀z,‖(S z).coeff i j p‖≤b:=
  ⟨(C z0).Sprice.price i j p,fun z=>(C z).Sprice.bound i j p⟩

theorem actualCompactAFiniteWitnessJan02 (i j:SpinCompression N M)(p:(A z0).Path i j):
    ∃b:ℝ,∀z,‖(A z).coeff i j p‖≤b:=
  ⟨(C z0).Aprice.price i j p,fun z=>(C z).Aprice.bound i j p⟩

theorem actualCompactFreeEpFiniteWitnessJan02 (i:SpinSite M)(j:SpinSite N)(p:(freeEp z0).Path i j):
    ∃b:ℝ,∀z,‖(freeEp z).coeff i j p‖≤b:=
  ⟨(C z0).freeEp.price i j p,fun z=>(C z).freeEp.bound i j p⟩

theorem actualCompactFreeEhFiniteWitnessJan02 (i:SpinSite N)(j:SpinSite M)(p:(freeEh z0).Path i j):
    ∃b:ℝ,∀z,‖(freeEh z).coeff i j p‖≤b:=
  ⟨(C z0).freeEh.price i j p,fun z=>(C z).freeEh.bound i j p⟩

theorem actualCompactEFiniteWitnessJan02 (i j:SpinCompression N M)(p:(E z0).Path i j):
    ∃b:ℝ,∀z,‖(E z).coeff i j ((uE z).shape i j p)‖≤b:=by
  refine ⟨(C z0).Eprice.price i j p,?_⟩
  intro z
  have h:=actualCorrectedCompactAllGroupedLeavesReplayJan02 hs s
    (X z0) (X z) (F z0) (F z) (Vs z0) (Vs z) (W z0) (W z)
    cutF cutC η K a rX rF rVs rC prior ω hη hK
  exact ((C z).Eprice.bound i j ((uE z).shape i j p)).trans_eq (h.1 i j p).symm

theorem actualCompactEpDiffFiniteWitnessJan02 (i:SpinSite M)(j:SpinSite N)(p:(ep z0).Path i j):
    ∃b:ℝ,∀z,‖(ep z).coeff i j ((uEp z).shape i j p)‖≤b:=by
  refine ⟨(C z0).EpDiff.price i j p,?_⟩
  intro z
  have h:=actualCorrectedCompactAllGroupedLeavesReplayJan02 hs s
    (X z0) (X z) (F z0) (F z) (Vs z0) (Vs z) (W z0) (W z)
    cutF cutC η K a rX rF rVs rC prior ω hη hK
  exact ((C z).EpDiff.bound i j ((uEp z).shape i j p)).trans_eq (h.2.1 i j p).symm

theorem actualCompactEhDiffFiniteWitnessJan02 (i:SpinSite N)(j:SpinSite M)(p:(eh z0).Path i j):
    ∃b:ℝ,∀z,‖(eh z).coeff i j ((uEh z).shape i j p)‖≤b:=by
  refine ⟨(C z0).EhDiff.price i j p,?_⟩
  intro z
  have h:=actualCorrectedCompactAllGroupedLeavesReplayJan02 hs s
    (X z0) (X z) (F z0) (F z) (Vs z0) (Vs z) (W z0) (W z)
    cutF cutC η K a rX rF rVs rC prior ω hη hK
  exact ((C z).EhDiff.bound i j ((uEh z).shape i j p)).trans_eq (h.2.2 i j p).symm

end
end Step17Source.Occupied.Marked
