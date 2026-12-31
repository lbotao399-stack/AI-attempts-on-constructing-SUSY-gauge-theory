import PatchGap.Word

/-! Reversing the entire ordered list transposes the exact transport. Even a path that visits the same edge repeatedly is a genuine group element. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

open ActualU1GaugeAdmissionU01

def inverseWord (p : List (Link n × Bool)) :=
  p.reverse.map fun e => (e.1,!e.2)

theorem word_append (V : Config n) (p q : List (Link n × Bool)) :
    word V (p ++ q) = word V p * word V q := by
  induction p with
  | nil => simp [word]
  | cons e p ih => simp [word,ih,mul_assoc]

theorem word_reverse (V : Config n) (p : List (Link n × Bool)) :
    word V (inverseWord p) = star (word V p) := by
  induction p with
  | nil => simp [inverseWord,word]
  | cons e p ih =>
    rw [word,star_mul,← ih]
    simp only [inverseWord,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,
      word_append,word,mul_one]
    cases h : e.2 <;> simp [value,h]

theorem word_group (V : Config n) (p : List (Link n × Bool)) :
    ∃ g : SU2, word V p = fundamental g := by
  induction p with
  | nil => exact ⟨1,rfl⟩
  | cons e p ih =>
    obtain ⟨g,q⟩ := ih
    rw [word,q,value]
    split
    · exact ⟨V e.1*g,rfl⟩
    exact ⟨(V e.1)⁻¹*g,rfl⟩

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.inverseWord
#print axioms XuGap.PatchGap.word_append
#print axioms XuGap.PatchGap.word_reverse
#print axioms XuGap.PatchGap.word_group
