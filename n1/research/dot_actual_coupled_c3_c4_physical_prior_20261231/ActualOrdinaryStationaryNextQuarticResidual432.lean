import ActualOrdinaryStationaryThirdPhysicalJet432
import ActualOrdinaryStationaryNextCubicResidual432

noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix Step17Source.Occupied.HardTwo
open XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]

/-- Literal physical SU2 chord-sine relation. Both vector norm
squares come from one iPauli coordinate convention. In particular
the fourth-order correction to one half chord² is +|k1|⁴/8. -/
theorem actualOrdinaryChordSineIdentity432 (r:ℝ):
    2*(1-Real.cos r)-Real.sin r^2=(1-Real.cos r)^2:=by
  nlinarith [Real.sin_sq_add_cos_sq r]

/-- Actual one prior C3 based-curvature second slot, from the same
literal common-root transported face. At flat, path transport adds
[pathLog1,F1] exactly once. -/
def actualClassicalC3BasedSecond432 (r:ActualOrdinaryClassicalC3Record N)
    (A:FirstStationaryPotential N)(j c:Fin 3):ℝ:=
  actualOrdinaryPathQuadratic A (actualClassicalC3PlaquetteRoot r j)
      (actualClassicalC3PlaquettePath r j) c+
    actualOrdinaryColorBracket
      (fun a=>actualStationaryLinearPathIntegral A a r.root (r.route j))
      (fun a=>actualClassicalC3LinearSlot r A j a) c

/-- Actual complete prior C3 fourth coefficient: one of the three
numbered occurrences at order2, the others at order1. Preserve
repeat faces and actual full signed coefficient. -/
def actualOrdinaryClassicalC3QuarticComplete432 {Key:Type}
    (record:Key→ActualOrdinaryClassicalC3Record N)(A:FirstStationaryPotential N):ℝ:=
  ∑' p:Key,∑ c:Fin 3→Fin 3,
    let r:=record p
    let F:=fun j=>actualClassicalC3LinearSlot r A j (c j)
    let Q:=fun j=>actualClassicalC3BasedSecond432 r A j (c j)
    (r.coeff*r.tint c)*(Q 0*F 1*F 2+F 0*Q 1*F 2+F 0*F 1*Q 2)

def actualClassicalC4LinearSlot432 (r:ActualOrdinaryClassicalC4Record N)
    (A:FirstStationaryPotential N)(j:Fin 4)(c:Fin 3):ℝ:=
  let p:=r.plane j
  actualStationaryLinearPathIntegral A c (actualOccupiedPaperRouteEnd r.root (r.route j))
    [.inl p.val.1,.inl p.val.2,.inr p.val.1,.inr p.val.2]

/-- Actual prior C4 leading complete four ordered curvature reads.
No transport derivative survives at this degree, but original route
and full support remain with each record. -/
def actualOrdinaryClassicalC4LeadingComplete432 {Key:Type}
    (record:Key→ActualOrdinaryClassicalC4Record N)(A:FirstStationaryPotential N):ℝ:=
  ∑' p:Key,∑ c:Fin 4→Fin 3,
    let r:=record p
    (r.coeff*r.tint c)*∏ j:Fin 4,actualClassicalC4LinearSlot432 r A j (c j)

/-- Direct fine and soft noise chord fourth corrections, physical
color norm fourth, all 384 normalized channels once. -/
def actualOrdinaryStationaryChordQuartic432 (step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(A:FirstStationaryPotential N)(B:FirstStationaryPotential M):ℝ:=
  (∑ h:ActualOrdinaryStationaryChannel,
    let center:Paper.Lattice N:=fun _=>(((step.L-1)/2:ℕ):ZMod N.val)
    let Ah:=actualOrdinarySignedPotential center h A
    let Bh:=actualOrdinarySignedPotential 0 h B
    let F:=actualOrdinaryStationaryF1 Ah
    let Q:=actualOrdinaryStationaryNoise1 step data cutF Ah Bh
    (row.cdfine/8)*(∑ p:Paper.Lattice N×HistTwo,
      (∑ c:Fin 3,F (p.1,p.2,c)^2)^2)+
      (step.κ/8)*(∑ b:ActualStationaryLink M,(∑ c:Fin 3,Q (b,c)^2)^2))/
    (Fintype.card ActualOrdinaryStationaryChannel:ℝ)

/-- Actual full signed uncut unit quartic prior to stationary
substitution. COMPLETE row jet E3 uses sine coordinate. -/
def actualOrdinaryStationaryFullQuartic432 {K3 K4:Type}
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)
    (record3:K3→ActualOrdinaryClassicalC3Record N)
    (record4:K4→ActualOrdinaryClassicalC4Record N)
    (A:FirstStationaryPotential N)(B:FirstStationaryPotential M):ℝ:=
  let E1:=actualOrdinaryStationaryE1 gaugeHs step row data cutF A B
  let E2:=actualOrdinaryStationaryE2 gaugeHs step row data cutF A B
  let E3:=actualOrdinaryStationaryE3_432 gaugeHs step row data cutF A B
  (∑ i:ActualOrdinaryStationaryRow N M,E1 i*E3 i+(1/2:ℝ)*(E2 i)^2)+
    actualOrdinaryStationaryChordQuartic432 step row data cutF A B+
    actualOrdinaryClassicalC3QuarticComplete432 record3 A+
    actualOrdinaryClassicalC4LeadingComplete432 record4 A

/-- Actual complete signed stationary quartic after the true active
tree solve. a3 cancels by the same normal equation; a2 contributes
negative half of the exact true cubic-force inverse energy. -/
def actualOrdinaryStationaryOutputQuartic432 {K3 K4:Type}
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(T:ActualStationaryPaperTree N)
    (record3:K3→ActualOrdinaryClassicalC3Record N)
    (record4:K4→ActualOrdinaryClassicalC4Record N)
    (B:FirstStationaryPotential M):ℝ:=
  let A:=actualOrdinaryStationaryAtree gaugeHs step T B
  let F:=actualOrdinaryStationaryForce2 gaugeHs step row data cutF T record3 A B
  let H:=actualOrdinaryStationaryHtree gaugeHs step row data cutF T
  actualOrdinaryStationaryFullQuartic432 gaugeHs step row data cutF record3 record4 A B-
    (1/2:ℝ)*∑ j:actualOrdinaryStationaryActive T,F j*(H⁻¹ *ᵥ F) j

/-- True outgoing unit base quartic from appended ordinary gauge
history and outgoing row constants. No noise or prior correction
inside this coefficient. -/
def actualOrdinaryOutputBaseQuartic432
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(B:FirstStationaryPotential M):ℝ:=
  (∑ h:ActualOrdinaryStationaryChannel,
    let U:=actualOrdinarySignedPotential 0 h B
    let F1:=actualOrdinaryStationaryF1 U
    let F2:=actualOrdinaryStationaryF2 U
    let F3:=actualOrdinaryStationaryF3_432 U
    let R:=actualOrdinaryOutputRowView432 row
    let hs:=gaugeHs++[step]
    let E1:=actualOrdinaryStationaryEll0 hs R F1
    let E2:=fun p=>actualOrdinaryStationaryEll0 hs R F2 p+
      actualOrdinaryStationaryEll1 hs R U F1 p
    let E3:=fun p=>actualOrdinaryStationaryEll0 hs R F3 p+
      actualOrdinaryStationaryEll1 hs R U F2 p+
      actualOrdinaryStationaryEll2_432 hs R U F1 p
    (∑ p:Paper.Lattice M×HistTwo×Fin 3,
      row.cdout*(F1 p*F3 p+(1/2:ℝ)*(F2 p)^2)+
      E1 p*E3 p+(1/2:ℝ)*(E2 p)^2)+
    (row.cdout/8)*∑ p:Paper.Lattice M×HistTwo,
      (∑ c:Fin 3,F1 (p.1,p.2,c)^2)^2)/
    (Fintype.card ActualOrdinaryStationaryChannel:ℝ)

/-- Actual next quartic Ward residual. Use the newly constructed
actual output C3 bank's quartic, not its leading cubic or an
independent replacement. The next n=4 Laurent lift is separate. -/
def actualOrdinaryNextQuarticResidual432 {K3 K4 New3:Type}
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(T:ActualStationaryPaperTree N)
    (record3:K3→ActualOrdinaryClassicalC3Record N)
    (record4:K4→ActualOrdinaryClassicalC4Record N)
    (new3:New3→ActualOrdinaryClassicalC3Record M)
    (B:FirstStationaryPotential M):ℝ:=
  actualOrdinaryStationaryOutputQuartic432 gaugeHs step row data cutF T record3 record4 B-
    actualOrdinaryOutputBaseQuartic432 gaugeHs step row B-
    actualOrdinaryClassicalC3QuarticComplete432 new3 B

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryChordSineIdentity432
