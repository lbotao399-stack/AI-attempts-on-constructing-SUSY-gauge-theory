import XuGap.ContinuumDomain
import XuGap.ActualCenteredWardLocality
import XuGap.ApartRegions
noncomputable section
open Set
namespace XuGap
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {R : UnitResolution H} (X : ContinuumFields R ι)

def actualLocalLinearRow (O : Set Momentum) (p : Bool) : Submodule ℂ (Module.End ℂ R.smooth) :=
  Submodule.span ℂ {A | ∃ (i:ι) (f:SpaceTest), HasCompactSupport (⇑f:Momentum→ℂ) ∧
    tsupport f⊆O ∧ X.parity i=p ∧ A=(X.smear i f).act}

def actualParitySign (p q : Bool) : ℂ := if p&&q then -1 else 1

theorem actualParitySign_sq (p q : Bool) : actualParitySign p q*actualParitySign p q=1 := by
  cases p <;> cases q <;> simp [actualParitySign]

theorem actualLocalLinearRow_pair {O V : Set Momentum} (hO : apart O V) (p q : Bool)
    {A B : Module.End ℂ R.smooth} (hA : A∈actualLocalLinearRow X O p)
    (hB : B∈actualLocalLinearRow X V q) :
    A*B=actualParitySign p q • (B*A) := by
  classical
  induction hA using Submodule.span_induction with
  | mem A hA =>
    obtain ⟨i,f,hf,hfs,hpar,rfl⟩ := hA
    induction hB using Submodule.span_induction with
    | mem B hB =>
      obtain ⟨j,g,hg,hgs,hpar',rfl⟩ := hB
      have h := X.localPair i j f g hf hg (apart_mono hO hfs hgs)
      rw [hpar,hpar'] at h
      cases p <;> cases q
      all_goals try simpa [actualParitySign] using h
      change (X.smear i f).act * (X.smear j g).act = (-1:ℂ) • ((X.smear j g).act*(X.smear i f).act)
      calc
        _ = -((X.smear j g).act*(X.smear i f).act) := by simpa using h
        _ = _ := (neg_one_smul ℂ _).symm
    | zero => simp
    | add B C _ _ hB hC => simp only [mul_add,add_mul,smul_add,hB,hC]
    | smul a B _ hB => rw [mul_smul_comm,hB,smul_mul_assoc,smul_comm]
  | zero => simp
  | add A C _ _ hA hC => simp only [add_mul,mul_add,smul_add,hA,hC]
  | smul a A _ hA => rw [smul_mul_assoc,hA,mul_smul_comm,smul_comm]

theorem actualLocalLinear_centeredWard {O V : Set Momentum} (hO : apart O V) (p s : Bool)
    (Q F G U V' : Module.End ℂ R.smooth) (a b : ℂ)
    (hF : F∈actualLocalLinearRow X O p) (hG : G∈actualLocalLinearRow X O p)
    (hU : U∈actualLocalLinearRow X V p) (hV : V'∈actualLocalLinearRow X V p)
    (hQF : gradedDiff Q F (p&&s)∈actualLocalLinearRow X O (p != s))
    (hQG : gradedDiff Q G (p&&s)∈actualLocalLinearRow X O (p != s)) :
    Commute (oddDiff Q (F*G-a • 1)) (U*V'-b • 1) := by
  exact actualCenteredOddDiff_product_remote Q F G U V' (p&&s) a b
    (actualParitySign p p) (actualParitySign (p != s) p)
    (actualParitySign_sq p p) (actualParitySign_sq (p != s) p)
    (actualLocalLinearRow_pair X hO p p hF hU)
    (actualLocalLinearRow_pair X hO p p hF hV)
    (actualLocalLinearRow_pair X hO p p hG hU)
    (actualLocalLinearRow_pair X hO p p hG hV)
    (actualLocalLinearRow_pair X hO _ p hQF hU)
    (actualLocalLinearRow_pair X hO _ p hQF hV)
    (actualLocalLinearRow_pair X hO _ p hQG hU)
    (actualLocalLinearRow_pair X hO _ p hQG hV)

#print axioms XuGap.actualParitySign_sq
#print axioms XuGap.actualLocalLinearRow_pair
#print axioms XuGap.actualLocalLinear_centeredWard
end XuGap