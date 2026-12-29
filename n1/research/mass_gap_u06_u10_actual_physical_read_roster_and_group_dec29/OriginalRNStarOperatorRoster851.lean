import XuGap.ActualCommonRNPrimitiveLinearAlgebra
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.Nat.Pairing
namespace XuGap.NativeSchwartz
noncomputable section
open Set
/-- Countable syntax of original bounded operators, not an abstractly
chosen independent operator algebra in the fiber. -/
inductive OriginalRNStarOpExpr851 where
  | seed : ℕ→OriginalRNStarOpExpr851
  | unit : OriginalRNStarOpExpr851
  | add : OriginalRNStarOpExpr851→OriginalRNStarOpExpr851→OriginalRNStarOpExpr851
  | sub : OriginalRNStarOpExpr851→OriginalRNStarOpExpr851→OriginalRNStarOpExpr851
  | mul : OriginalRNStarOpExpr851→OriginalRNStarOpExpr851→OriginalRNStarOpExpr851
  | scale : ℚ×ℚ→OriginalRNStarOpExpr851→OriginalRNStarOpExpr851
  | adj : OriginalRNStarOpExpr851→OriginalRNStarOpExpr851

def originalRNStarOpCode851 : OriginalRNStarOpExpr851→ℕ
  | .seed n=>Nat.pair 0 n
  | .unit=>Nat.pair 1 0
  | .add a b=>Nat.pair 2 (Nat.pair (originalRNStarOpCode851 a) (originalRNStarOpCode851 b))
  | .sub a b=>Nat.pair 3 (Nat.pair (originalRNStarOpCode851 a) (originalRNStarOpCode851 b))
  | .mul a b=>Nat.pair 4 (Nat.pair (originalRNStarOpCode851 a) (originalRNStarOpCode851 b))
  | .scale c a=>Nat.pair 5 (Nat.pair (Encodable.encode c) (originalRNStarOpCode851 a))
  | .adj a=>Nat.pair 6 (originalRNStarOpCode851 a)

theorem originalRNStarOpCode_injective851:Function.Injective originalRNStarOpCode851 := by
  intro x y h
  induction x generalizing y <;> cases y <;> simp [originalRNStarOpCode851,Nat.pair_eq_pair] at h ⊢
  all_goals try omega
  all_goals try aesop

noncomputable instance : Encodable OriginalRNStarOpExpr851:=Encodable.ofInj originalRNStarOpCode851 originalRNStarOpCode_injective851

variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 (B:ℕ→H→L[ℂ]H)

def originalRNStarOpEval851 : OriginalRNStarOpExpr851→H→L[ℂ]H
  | .seed n=>B n
  | .unit=>1
  | .add a b=>originalRNStarOpEval851 a+originalRNStarOpEval851 b
  | .sub a b=>originalRNStarOpEval851 a-originalRNStarOpEval851 b
  | .mul a b=>originalRNStarOpEval851 a*originalRNStarOpEval851 b
  | .scale c a=>actualRatComplex c•originalRNStarOpEval851 a
  | .adj a=>star (originalRNStarOpEval851 a)

def originalRNStarOpRosterExpr851 (n:ℕ):OriginalRNStarOpExpr851:=
  (Encodable.decode n).getD (.seed 0)
def originalRNStarOpRoster851 (n:ℕ):H→L[ℂ]H:=originalRNStarOpEval851 B (originalRNStarOpRosterExpr851 n)

theorem originalRNStarOpRoster_encode851 (e:OriginalRNStarOpExpr851):
    originalRNStarOpRoster851 B (Encodable.encode e)=originalRNStarOpEval851 B e:=by
  simp [originalRNStarOpRoster851,originalRNStarOpRosterExpr851,Encodable.encodek]

theorem originalRNStarOpRoster_seed851 (n:ℕ):
    originalRNStarOpRoster851 B (Encodable.encode (OriginalRNStarOpExpr851.seed n))=B n:=
  originalRNStarOpRoster_encode851 B (.seed n)
theorem originalRNStarOpRoster_closed851 (n m:ℕ) (c:ℚ×ℚ):
    (∃ k,originalRNStarOpRoster851 B k=1)∧
    (∃ k,originalRNStarOpRoster851 B k=originalRNStarOpRoster851 B n+originalRNStarOpRoster851 B m)∧
    (∃ k,originalRNStarOpRoster851 B k=originalRNStarOpRoster851 B n-originalRNStarOpRoster851 B m)∧
    (∃ k,originalRNStarOpRoster851 B k=originalRNStarOpRoster851 B n*originalRNStarOpRoster851 B m)∧
    (∃ k,originalRNStarOpRoster851 B k=actualRatComplex c•originalRNStarOpRoster851 B n)∧
    (∃ k,originalRNStarOpRoster851 B k=star (originalRNStarOpRoster851 B n)) := by
  exact ⟨⟨Encodable.encode OriginalRNStarOpExpr851.unit,originalRNStarOpRoster_encode851 B .unit⟩,
    ⟨Encodable.encode (OriginalRNStarOpExpr851.add (originalRNStarOpRosterExpr851 n) (originalRNStarOpRosterExpr851 m)),originalRNStarOpRoster_encode851 B _⟩,
    ⟨Encodable.encode (OriginalRNStarOpExpr851.sub (originalRNStarOpRosterExpr851 n) (originalRNStarOpRosterExpr851 m)),originalRNStarOpRoster_encode851 B _⟩,
    ⟨Encodable.encode (OriginalRNStarOpExpr851.mul (originalRNStarOpRosterExpr851 n) (originalRNStarOpRosterExpr851 m)),originalRNStarOpRoster_encode851 B _⟩,
    ⟨Encodable.encode (OriginalRNStarOpExpr851.scale c (originalRNStarOpRosterExpr851 n)),originalRNStarOpRoster_encode851 B _⟩,
    ⟨Encodable.encode (OriginalRNStarOpExpr851.adj (originalRNStarOpRosterExpr851 n)),originalRNStarOpRoster_encode851 B _⟩⟩

theorem originalRNStarOpEval_center851 (P:H→L[ℂ]H) (hP:star P=P) (h:∀ n,Commute P (B n)) (e:OriginalRNStarOpExpr851):
    Commute P (originalRNStarOpEval851 B e) := by
  induction e with
  | seed n=>exact h n
  | unit=>exact Commute.one_right _
  | add a b ha hb=>exact ha.add_right hb
  | sub a b ha hb=>exact ha.sub_right hb
  | mul a b ha hb=>exact ha.mul_right hb
  | scale c a ha=>exact ha.smul_right _
  | adj a ha=>simpa only [hP] using ha.star_star
theorem originalRNStarOpRoster_center851 (P:H→L[ℂ]H) (hP:star P=P) (h:∀ n,Commute P (B n)) (n:ℕ):
    Commute P (originalRNStarOpRoster851 B n):=originalRNStarOpEval_center851 B P hP h _

#print axioms originalRNStarOpRoster_encode851
#print axioms originalRNStarOpRoster_seed851
#print axioms originalRNStarOpRoster_closed851
#print axioms originalRNStarOpEval_center851
#print axioms originalRNStarOpRoster_center851
end
end XuGap.NativeSchwartz
