import XuGap.ActualStationaryGeneratedJets948
import XuGap.ActualNativeQuaternionicMatrix

/-! Original occupied stationary §2: the algebraic quaternionic
reality propagates through the actual coefficient jets, inverse and
lower subtraction, before any rooted coefficient averaging. -/
noncomputable section
namespace XuGap.ActualStationaryJetReality948
open scoped Matrix
open Matrix
open XuGap.ActualStationaryGeneratedJets948
open XuGap.ActualNativeQuaternionicMatrix
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ
local notation "JetM" => Jet (R:=M)

def realJet (J:M) (A:JetM) : Prop :=
  jReal J A.c0 ∧ jReal J A.c1 ∧ jReal J A.c2

omit [DecidableEq I] in
theorem jzero (J:M):jReal J (0:M) := by
  unfold jReal
  simp

omit [DecidableEq I] in
theorem jneg (J A:M) (h:jReal J A):jReal J (-A) := by
  convert jReal_sub J (0:M) A (jzero J) h using 1
  simp

theorem real_one (J:M):realJet J one :=
  ⟨jReal_one J,jzero J,jzero J⟩

theorem real_add (J:M) (A B:JetM) (ha:realJet J A) (hb:realJet J B) :
    realJet J (add A B) :=
  ⟨jReal_add J _ _ ha.1 hb.1,jReal_add J _ _ ha.2.1 hb.2.1,
    jReal_add J _ _ ha.2.2 hb.2.2⟩

theorem real_sub (J:M) (A B:JetM) (ha:realJet J A) (hb:realJet J B) :
    realJet J (sub A B) :=
  ⟨jReal_sub J _ _ ha.1 hb.1,jReal_sub J _ _ ha.2.1 hb.2.1,
    jReal_sub J _ _ ha.2.2 hb.2.2⟩

theorem real_neg (J:M) (A:JetM) (ha:realJet J A) :
    realJet J (neg A) :=
  ⟨jneg J _ ha.1,jneg J _ ha.2.1,jneg J _ ha.2.2⟩

theorem real_mul (J:M) (A B:JetM) (ha:realJet J A) (hb:realJet J B) :
    realJet J (mul A B) :=
  ⟨jReal_mul J _ _ ha.1 hb.1,
   jReal_add J _ _ (jReal_mul J _ _ ha.1 hb.2.1) (jReal_mul J _ _ ha.2.1 hb.1),
   jReal_add J _ _ (jReal_add J _ _ (jReal_mul J _ _ ha.1 hb.2.2)
     (jReal_mul J _ _ ha.2.1 hb.2.1)) (jReal_mul J _ _ ha.2.2 hb.1)⟩

theorem real_triple (J:M) (A B C:JetM) (ha:realJet J A) (hb:realJet J B) (hc:realJet J C) :
    realJet J (triple A B C) := real_mul J _ _ (real_mul J _ _ ha hb) hc

theorem real_inverse (J:M) (Z Q:JetM) (hz:realJet J Z)
    (h:mul Z Q=XuGap.ActualStationaryGeneratedJets948.one) (hq:Q.c0*Z.c0=1) : realJet J Q := by
  have h0 : Z.c0*Q.c0=1 := congrArg Jet.c0 h
  have hq0:=jReal_inverse J Z.c0 Q.c0 hz.1 h0 hq
  refine ⟨hq0,?_,?_⟩
  · rw [inv1 Z Q h hq]
    exact jneg J _ (jReal_mul J _ _ (jReal_mul J _ _ hq0 hz.2.1) hq0)
  · rw [inv2 Z Q h hq]
    exact jReal_sub J _ _ (jReal_mul J _ _ (jReal_mul J _ _
      (jReal_mul J _ _ (jReal_mul J _ _ hq0 hz.2.1) hq0) hz.2.1) hq0)
      (jReal_mul J _ _ (jReal_mul J _ _ hq0 hz.2.2) hq0)

theorem real_unmatched (J:M) (H Dd Q D G:JetM) (hH:realJet J H)
    (hd:realJet J Dd) (hq:realJet J Q) (hD:realJet J D) (hG:realJet J G) :
    realJet J (unmatched H Dd Q D G) := by
  apply real_sub
  · exact real_neg J _ (real_triple J _ _ _ (real_sub J _ _ (real_one J) hH)
      (real_triple J _ _ _ hd hq hD) hH)
  · exact real_triple J _ _ _ (real_sub J _ _ (real_one J) hH) hG hH

end XuGap.ActualStationaryJetReality948
end

#print axioms XuGap.ActualStationaryJetReality948.real_mul
#print axioms XuGap.ActualStationaryJetReality948.real_inverse
#print axioms XuGap.ActualStationaryJetReality948.real_unmatched
