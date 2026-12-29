import XuGap.ActualCommonRNPrimitiveLinearAlgebra
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.Nat.Pairing
namespace XuGap.NativeSchwartz
noncomputable section
open Set
/-- Countable syntax of original bounded operators, not an abstractly
chosen independent operator algebra in the fiber. -/
inductive OriginalRNOpExpr851 where
  | seed : ℕ→OriginalRNOpExpr851
  | unit : OriginalRNOpExpr851
  | add : OriginalRNOpExpr851→OriginalRNOpExpr851→OriginalRNOpExpr851
  | sub : OriginalRNOpExpr851→OriginalRNOpExpr851→OriginalRNOpExpr851
  | mul : OriginalRNOpExpr851→OriginalRNOpExpr851→OriginalRNOpExpr851
  | scale : ℚ×ℚ→OriginalRNOpExpr851→OriginalRNOpExpr851

def originalRNOpCode851 : OriginalRNOpExpr851→ℕ
  | .seed n=>Nat.pair 0 n
  | .unit=>Nat.pair 1 0
  | .add a b=>Nat.pair 2 (Nat.pair (originalRNOpCode851 a) (originalRNOpCode851 b))
  | .sub a b=>Nat.pair 3 (Nat.pair (originalRNOpCode851 a) (originalRNOpCode851 b))
  | .mul a b=>Nat.pair 4 (Nat.pair (originalRNOpCode851 a) (originalRNOpCode851 b))
  | .scale c a=>Nat.pair 5 (Nat.pair (Encodable.encode c) (originalRNOpCode851 a))

theorem originalRNOpCode_injective851:Function.Injective originalRNOpCode851 := by
  intro x y h
  induction x generalizing y <;> cases y <;> simp [originalRNOpCode851,Nat.pair_eq_pair] at h ⊢
  all_goals try omega
  all_goals try aesop

noncomputable instance : Encodable OriginalRNOpExpr851:=Encodable.ofInj originalRNOpCode851 originalRNOpCode_injective851

variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 (B:ℕ→H→L[ℂ]H)

def originalRNOpEval851 : OriginalRNOpExpr851→H→L[ℂ]H
  | .seed n=>B n
  | .unit=>1
  | .add a b=>originalRNOpEval851 a+originalRNOpEval851 b
  | .sub a b=>originalRNOpEval851 a-originalRNOpEval851 b
  | .mul a b=>originalRNOpEval851 a*originalRNOpEval851 b
  | .scale c a=>actualRatComplex c•originalRNOpEval851 a

def originalRNOpRosterExpr851 (n:ℕ):OriginalRNOpExpr851:=
  (Encodable.decode n).getD (.seed 0)
def originalRNOpRoster851 (n:ℕ):H→L[ℂ]H:=originalRNOpEval851 B (originalRNOpRosterExpr851 n)

theorem originalRNOpRoster_encode851 (e:OriginalRNOpExpr851):
    originalRNOpRoster851 B (Encodable.encode e)=originalRNOpEval851 B e:=by
  simp [originalRNOpRoster851,originalRNOpRosterExpr851,Encodable.encodek]

theorem originalRNOpRoster_seed851 (n:ℕ):
    originalRNOpRoster851 B (Encodable.encode (OriginalRNOpExpr851.seed n))=B n:=
  originalRNOpRoster_encode851 B (.seed n)
theorem originalRNOpRoster_closed851 (n m:ℕ) (c:ℚ×ℚ):
    (∃ k,originalRNOpRoster851 B k=1)∧
    (∃ k,originalRNOpRoster851 B k=originalRNOpRoster851 B n+originalRNOpRoster851 B m)∧
    (∃ k,originalRNOpRoster851 B k=originalRNOpRoster851 B n-originalRNOpRoster851 B m)∧
    (∃ k,originalRNOpRoster851 B k=originalRNOpRoster851 B n*originalRNOpRoster851 B m)∧
    (∃ k,originalRNOpRoster851 B k=actualRatComplex c•originalRNOpRoster851 B n) := by
  exact ⟨⟨Encodable.encode OriginalRNOpExpr851.unit,originalRNOpRoster_encode851 B .unit⟩,
    ⟨Encodable.encode (OriginalRNOpExpr851.add (originalRNOpRosterExpr851 n) (originalRNOpRosterExpr851 m)),originalRNOpRoster_encode851 B _⟩,
    ⟨Encodable.encode (OriginalRNOpExpr851.sub (originalRNOpRosterExpr851 n) (originalRNOpRosterExpr851 m)),originalRNOpRoster_encode851 B _⟩,
    ⟨Encodable.encode (OriginalRNOpExpr851.mul (originalRNOpRosterExpr851 n) (originalRNOpRosterExpr851 m)),originalRNOpRoster_encode851 B _⟩,
    ⟨Encodable.encode (OriginalRNOpExpr851.scale c (originalRNOpRosterExpr851 n)),originalRNOpRoster_encode851 B _⟩⟩

theorem originalRNOpEval_center851 (P:H→L[ℂ]H) (h:∀ n,Commute P (B n)) (e:OriginalRNOpExpr851):
    Commute P (originalRNOpEval851 B e) := by
  induction e with
  | seed n=>exact h n
  | unit=>exact Commute.one_right _
  | add a b ha hb=>exact ha.add_right hb
  | sub a b ha hb=>exact ha.sub_right hb
  | mul a b ha hb=>exact ha.mul_right hb
  | scale c a ha=>exact ha.smul_right _
theorem originalRNOpRoster_center851 (P:H→L[ℂ]H) (h:∀ n,Commute P (B n)) (n:ℕ):
    Commute P (originalRNOpRoster851 B n):=originalRNOpEval_center851 B P h _

#print axioms originalRNOpRoster_encode851
#print axioms originalRNOpRoster_seed851
#print axioms originalRNOpRoster_closed851
#print axioms originalRNOpEval_center851
#print axioms originalRNOpRoster_center851
end
end XuGap.NativeSchwartz
