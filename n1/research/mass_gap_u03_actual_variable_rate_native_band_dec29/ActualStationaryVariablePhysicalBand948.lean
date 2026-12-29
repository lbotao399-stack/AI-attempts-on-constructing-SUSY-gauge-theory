import XuGap.ActualStationaryTerminalBoundBand948
import XuGap.ActualStationaryReflectedPhysicalInput948

/-! Variable-rate terminal original physical source → same native
Band. Same actual physical first/second curvature rosters, true
transport2 and real jets. Direct actual stage bound and no synthetic
fixed-rate history. Flatten price 12 occurs exactly once. -/
noncomputable section
namespace XuGap.ActualStationaryVariablePhysicalBand948
open scoped Matrix BigOperators
open XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Slot Op Config)
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativePhysicalSignJ
open XuGap.ActualNativeQuaternionicMatrix XuGap.ActualNativeSpectralProjection
open XuGap.ActualMagneticGraphProjector
open XuGap.ActualStationaryReflectedGraphRegistration948 XuGap.ActualStationaryReflectedPositive948
open XuGap.ActualStationaryReflectedRoster948 XuGap.ActualStationaryReflectedJet948
open XuGap.ActualStationaryReflectedTwoPhase948 XuGap.ActualStationaryReflectedPhysicalInput948
open XuGap.ActualStationaryReflectedPair948 XuGap.ActualStationaryReflectedPairReality948
open XuGap.ActualStationaryGeneratedJets948 XuGap.ActualStationaryGeneratedRoster948
open XuGap.ActualStationaryTwoPhaseReality948 XuGap.ActualStationaryJetReality948
open XuGap.ActualStationaryCOpPacketCtor948 XuGap.ActualStationaryTwoPhaseNativeBand948
open XuGap.ActualStationaryTerminalBoundBand948
variable {n:ℕ} [NeZero n] {M L R:Type*} {D:ℝ} {U:Config n}
variable {a T B C:ℝ}
local notation "Mat" => Matrix (FullIndex n) (FullIndex n) ℂ
local notation "J" => jMatrix n

structure PhysicalInput (P:Packet (n:=n) (M:=M) (L:=L) (R:=R) a T (C*(n:ℝ)⁻¹^2) 1) where
  A : Family (Slot n) M L 1
  B : Family (Slot n) M R 2
  regA : P.A=pushFamily A
  regB : P.B=pushFamily B
  hA : A.absRead P.u
  hB : B.absRead P.u
  H : Jet (R:=Op n)
  Dd : Jet (R:=Op n)
  Q : Jet (R:=Op n)
  F : Jet (R:=Op n)
  t2 : Op n
  ht : jReal pairPhysical t2
  hH : realJet pairPhysical H
  hd : realJet pairPhysical Dd
  hq : realJet pairPhysical Q
  hF : realJet pairPhysical F
  reg1 : A.read P.u=first H Dd Q F+t2
  reg2 : B.read P.u=second H Dd Q F t2

variable {P:Packet (n:=n) (M:=M) (L:=L) (R:=R) a T (C*(n:ℝ)⁻¹^2) 1}

theorem PhysicalInput.raw (S:PhysicalInput P):
    P.toNative.raw=pushMatrix (S.A.read P.u+S.B.read P.u):=by
  have hA:P.A.absRead P.u:=by rw [S.regA]; exact pushFamily_abs_read S.A P.u S.hA
  have hB:P.B.absRead P.u:=by rw [S.regB]; exact pushFamily_abs_read S.B P.u S.hB
  rw [P.same_raw hA hB,S.regA,S.regB,pushFamily_read,pushFamily_read,push_add]

theorem PhysicalInput.raw_real (S:PhysicalInput P):jReal J P.toNative.raw:=by
  apply real_raw_two_phase P.toNative (pushJet S.H) (pushJet S.Dd) (pushJet S.Q) (pushJet S.F) (pushMatrix S.t2)
    (reflected_real S.t2 S.ht) (reflected_realJet S.H S.hH) (reflected_realJet S.Dd S.hd)
    (reflected_realJet S.Q S.hq) (reflected_realJet S.F S.hF)
  rw [S.raw,S.reg1,S.reg2,push_add,push_add,push_first,push_second]

def PhysicalInput.band (S:PhysicalInput P)
    (hTB:T≤B) (hB:0≤B) (ha:0<a) (hC:0≤C) (hsmall:C*(n:ℝ)⁻¹^2≤1)
    (k:ℕ) (p:0≤D) (h:loops (seam U) (D*(n:ℝ)⁻¹^2))
    (t:nativeTime D (terminalPrice a (12*B) C) n):
    Band U (totalPrice D (terminalPrice a (12*B) C)) := by
  have d:0≤D*(n:ℝ)⁻¹^2:=by positivity
  have hl:=loss_ready t
  have q:loss (D*(n:ℝ)⁻¹^2)<1:=by linarith
  have hH:=occupied_real d h q k
  have hg:jReal J (graphC (occupiedNative k (seam U)) P.toNative.raw):=by
    unfold graphC
    exact jReal_mul J _ _ (jReal_mul J _ _ (jReal_sub J _ _ (jReal_one J) hH) S.raw_real) hH
  exact terminalBand P.toNative (by linarith) (by positivity) ha hC hsmall k p h t hg

theorem PhysicalInput.fields (S:PhysicalInput P)
    (hTB:T≤B) (hB:0≤B) (ha:0<a) (hC:0≤C) (hsmall:C*(n:ℝ)⁻¹^2≤1)
    (k:ℕ) (p:0≤D) (h:loops (seam U) (D*(n:ℝ)⁻¹^2))
    (t:nativeTime D (terminalPrice a (12*B) C) n):
    let b:=S.band hTB hB ha hC hsmall k p h t
    let Q:=positiveProjection (physicalRaw k (seam U)) (physicalRaw_hermitian k (seam U))
    b.H=Q ∧ b.C₀=graphC Q (S.A.read P.u+S.B.read P.u) ∧ b.width=k:=by
  have d:0≤D*(n:ℝ)⁻¹^2:=by positivity
  have hl:=loss_ready t
  have q:loss (D*(n:ℝ)⁻¹^2)<1:=by linarith
  have hh:=terminalBand_fields P.toNative (show 12*T≤12*B by linarith) (show 0≤12*B by positivity) ha hC hsmall k p h t
  have hH:=occupied_real d h q k
  have hg:jReal J (graphC (occupiedNative k (seam U)) P.toNative.raw):=by
    unfold graphC
    exact jReal_mul J _ _ (jReal_mul J _ _ (jReal_sub J _ _ (jReal_one J) hH) S.raw_real) hH
  specialize hh hg
  change (S.band hTB hB ha hC hsmall k p h t).H=sampledH k (seam U) ∧
    (S.band hTB hB ha hC hsmall k p h t).C₀=pullMatrix (graphC (occupiedNative k (seam U)) P.toNative.raw) ∧
    (S.band hTB hB ha hC hsmall k p h t).width=k at hh
  rw [S.raw,original_positive_graph_native k (seam U) _ d h q,←physical_positive_eq_sampled k (seam U) _ d h q] at hh
  exact hh

end XuGap.ActualStationaryVariablePhysicalBand948
end
#print axioms XuGap.ActualStationaryVariablePhysicalBand948.PhysicalInput.raw
#print axioms XuGap.ActualStationaryVariablePhysicalBand948.PhysicalInput.raw_real
#print axioms XuGap.ActualStationaryVariablePhysicalBand948.PhysicalInput.fields
