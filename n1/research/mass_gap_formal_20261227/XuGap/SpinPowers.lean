import XuGap.SlopeRules
import XuGap.DottedPowers

/-!
# The two homogeneous spin polynomials in a local tensor
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {m n : ℕ} {u d a : WeylPair}

def spinPower (m : ℕ) (u : WeylPair) (i : Fin (m+1)) :=
  u 0 ^ (m-i.val) * u 1 ^ i.val

def spinPairPower (m n : ℕ) (u d : WeylPair) : SpinSlots (m+1) (n+1) :=
  fun i => spinPower m u i.1 * spinPower n d i.2

theorem spinPair_line (m n : ℕ) (z : ℂ) :
    spinPairPower m n (spinLine z) (conj (spinLine z)) = extremal (m+1) (n+1) z := by
  ext i
  simp [spinPairPower,spinPower,spinLine,extremal]

theorem spinPair_dotted (n : ℕ) (u d : WeylPair) :
    spinPairPower 0 n u d = dottedMonomial n d := by
  ext i
  have e : i.1.val = 0 := by omega
  simp [spinPairPower,spinPower,dottedMonomial,e]

theorem spinPair_span (m n : ℕ) :
    Submodule.span ℂ (range fun v : WeylPair × WeylPair => spinPairPower m n v.1 v.2) = ⊤ := by
  apply top_unique
  rw [← extremal_span (m+1) (n+1) isOpen_univ univ_nonempty]
  apply Submodule.span_mono
  rintro _ ⟨z,_,rfl⟩
  exact ⟨(spinLine z,conj (spinLine z)),spinPair_line _ _ _⟩

theorem spinPair_ext {V : Type} [AddCommGroup V] [Module ℂ V]
    {L K : SpinSlots (m+1) (n+1) →ₗ[ℂ] V}
    (h : ∀ u d, L (spinPairPower m n u d) = K (spinPairPower m n u d)) : L = K := by
  apply LinearMap.ext
  intro x
  have e : x ∈ Submodule.span ℂ (range fun v : WeylPair × WeylPair =>
      spinPairPower m n v.1 v.2) := by rw [spinPair_span]; trivial
  induction e using Submodule.span_induction with
  | mem x hx => obtain ⟨a,rfl⟩ := hx; exact h _ _
  | zero => simp
  | add _ _ _ _ e f => rw [map_add,map_add,e,f]
  | smul _ _ _ e => rw [map_smul,map_smul,e]

#print axioms XuGap.spinPair_line
#print axioms XuGap.spinPair_dotted
#print axioms XuGap.spinPair_span
#print axioms XuGap.spinPair_ext

end XuGap
