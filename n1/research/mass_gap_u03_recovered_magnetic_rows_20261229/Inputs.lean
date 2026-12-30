import Recovered.Labels
import Recovered.Gram
import Recovered.Literal
import Recovered.Unconditional

/-! Four countable primitive jets and the actual degree-two transport on one physical field. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualFiniteSU2OverlapU01 (Config Op Slot)
variable {n k : ℕ} [NeZero n] {a b r : ℝ} {s : Selection} {A : Config n}
open XuGap.ActualStationaryGeneratedRoster948
open XuGap.ActualStationaryCompleteRadius948
open XuGap.ActualStationaryCompleteFamilyBudget948
open XuGap.ActualStationaryCountableMarkedEval948
open XuGap.ActualStationaryGeneratedJetRoster948
open XuGap.ActualStationaryGeneratedJets948
open XuGap.ActualStationaryCompleteGraphBudget948
open XuGap.ActualStationaryCompleteBudgetRead948
variable {M L : Type}
open XuGap.ActualStationaryCompleteGeneratedRead948
variable {E : Chart n M}
open XuGap.ActualStationaryReflectedPair948
open XuGap.ActualStationaryJetReality948 XuGap.ActualNativeQuaternionicMatrix

structure Piece (E : Chart n M) where
  rate : ℝ
  hr : 0 ≤ rate
  coeff : Cert E.d E.ρ rate
  late : window n 1 rate

structure Moved (E : Chart n M) where
  rate : ℝ
  hr : 0 ≤ rate
  coeff : Cert E.d E.ρ rate
  late : window n 2 rate

def Piece.read (P : Piece E) (A : Config n) := jetRead E P.coeff A

def Piece.cap (P : Piece E) := jetCap P.coeff

def Moved.read (P : Moved E) (A : Config n) := (jetRead E P.coeff A).c2

def Moved.cap (P : Moved E) := P.coeff.c2

theorem piece_ok (P : Piece E) (A : Config n) : P.coeff.p.ok (sample A E.mark) :=
  packet_ok (E:=E) P.coeff _ P.hr

theorem moved_ok (P : Moved E) (A : Config n) : P.coeff.p.ok (sample A E.mark) :=
  packet_ok (E:=E) P.coeff _ P.hr

theorem piece_price (P : Piece E)
    (q : A ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4)) :
    priced (measured s n) (P.read A) P.cap :=
  packet_price (E:=E) _ q P.hr P.late

theorem moved_price (P : Moved E)
    (q : A ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4)) :
    edges (P.read A) (P.cap * measured s n) :=
  transport_price (E:=E) _ q P.hr P.late

structure Data (E : Chart n M) (A : Config n) where
  H : Piece E
  U : Piece E
  Z : Piece E
  D : Piece E
  T : Moved E
  G : Comparison E (Z.read A).c0

def Data.pairedTerms (V : Data E A) : Prop :=
  realInput V.H.coeff.p ∧ realInput V.U.coeff.p ∧ realInput V.Z.coeff.p ∧
  realInput V.D.coeff.p ∧ paired V.T.coeff.p.p2

def Data.realTerms (V : Data E A) : Prop :=
  realJet pairPhysical (V.H.read A) ∧ realJet pairPhysical (V.U.read A) ∧
  realJet pairPhysical (V.Z.read A) ∧ realJet pairPhysical (V.D.read A) ∧
  jReal pairPhysical (V.T.read A)

theorem data_real {V : Data E A} (h : V.pairedTerms) : V.realTerms :=
  ⟨real_read h.1 A E.mark,real_read h.2.1 A E.mark,real_read h.2.2.1 A E.mark,
    real_read h.2.2.2.1 A E.mark,paired_eval h.2.2.2.2 (mark_real A E.mark)⟩

#print axioms XuGap.MagneticGrid.Recovered.Piece
#print axioms XuGap.MagneticGrid.Recovered.Moved
#print axioms XuGap.MagneticGrid.Recovered.Piece.read
#print axioms XuGap.MagneticGrid.Recovered.Piece.cap
#print axioms XuGap.MagneticGrid.Recovered.Moved.read
#print axioms XuGap.MagneticGrid.Recovered.Moved.cap
#print axioms XuGap.MagneticGrid.Recovered.piece_ok
#print axioms XuGap.MagneticGrid.Recovered.moved_ok
#print axioms XuGap.MagneticGrid.Recovered.piece_price
#print axioms XuGap.MagneticGrid.Recovered.moved_price
#print axioms XuGap.MagneticGrid.Recovered.Data
#print axioms XuGap.MagneticGrid.Recovered.Data.pairedTerms
#print axioms XuGap.MagneticGrid.Recovered.Data.realTerms
#print axioms XuGap.MagneticGrid.Recovered.data_real

end XuGap.MagneticGrid.Recovered
end
