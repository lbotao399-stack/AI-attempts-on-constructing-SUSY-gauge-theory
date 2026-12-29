import XuGap.ActualStationaryJetReality948

/-! Original stationary degree-one then degree-two matching:
first compute exact unmatched first coefficient; subtract its actual
lower output before extracting the second. It is incorrect to take
both orders from one uncorrected jet. -/
noncomputable section
namespace XuGap.ActualStationaryTwoPhaseReality948
open scoped Matrix
open XuGap.ActualStationaryGeneratedJets948
open XuGap.ActualStationaryJetReality948
open XuGap.ActualNativeQuaternionicMatrix
variable {R:Type*} [Ring R]
local notation "Jt" => Jet (R:=R)

def zeroJet : Jt := ⟨0,0,0⟩

def first (H Dd Q D:Jt): R := (unmatched H Dd Q D zeroJet).c1

/-- The transported degree-one row can itself have a t² term in a
link-coordinate Taylor expansion. Keep that actual term. -/
def degreeOne (H Dd Q D:Jt) (transport2:R):Jt := ⟨0,first H Dd Q D,transport2⟩

def second (H Dd Q D:Jt) (transport2:R): R := (unmatched H Dd Q D (degreeOne H Dd Q D transport2)).c2

theorem first_lower_matching (H Dd Q D:Jt) (transport2:R) (hH:mul H H=H)
    (h0:(unmatched H Dd Q D zeroJet).c0=0) :
    (unmatched H Dd Q D (degreeOne H Dd Q D transport2)).c0=0 ∧
    (unmatched H Dd Q D (degreeOne H Dd Q D transport2)).c1=0 := by
  have hp:=actual_unmatched_leading1 H Dd Q D zeroJet hH h0
  have h1:(1-H.c0)*first H Dd Q D*H.c0=first H Dd Q D:=hp
  have hc0:(coarseOutput H Dd Q D).c0=0:=by
    simpa [unmatched,lowerOutput,triple,mul,sub,one,zeroJet] using h0
  have hc1:(coarseOutput H Dd Q D).c1=first H Dd Q D:=by
    simp [first,unmatched,lowerOutput,triple,mul,sub,one,zeroJet]
  constructor
  · simp [unmatched,lowerOutput,triple,mul,sub,one,degreeOne,hc0]
  · simp only [unmatched,sub]
    rw [hc1]
    unfold lowerOutput
    rw [triple1]
    simp [sub,one,degreeOne,h1]

theorem second_projected (H Dd Q D:Jt) (transport2:R) (hH:mul H H=H)
    (h0:(unmatched H Dd Q D zeroJet).c0=0) :
    (1-H.c0)*second H Dd Q D transport2*H.c0=second H Dd Q D transport2 :=
  actual_unmatched_leading2 H Dd Q D (degreeOne H Dd Q D transport2) hH
    (first_lower_matching H Dd Q D transport2 hH h0).1
    (first_lower_matching H Dd Q D transport2 hH h0).2

variable {I:Type*} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ
local notation "JM" => Jet (R:=M)

theorem real_two_phase (J:M) (H Dd Q D:JM) (transport2:M) (ht:jReal J transport2) (hH:realJet J H)
    (hd:realJet J Dd) (hq:realJet J Q) (hD:realJet J D) :
    jReal J (first H Dd Q D) ∧ jReal J (second H Dd Q D transport2) := by
  have hz:realJet J zeroJet:=⟨jzero J,jzero J,jzero J⟩
  have h1:=real_unmatched J H Dd Q D zeroJet hH hd hq hD hz
  have hG:realJet J (degreeOne H Dd Q D transport2):=⟨jzero J,h1.2.1,ht⟩
  exact ⟨h1.2.1,(real_unmatched J H Dd Q D (degreeOne H Dd Q D transport2) hH hd hq hD hG).2.2⟩

end XuGap.ActualStationaryTwoPhaseReality948
end

#print axioms XuGap.ActualStationaryTwoPhaseReality948.first_lower_matching
#print axioms XuGap.ActualStationaryTwoPhaseReality948.second_projected
#print axioms XuGap.ActualStationaryTwoPhaseReality948.real_two_phase
