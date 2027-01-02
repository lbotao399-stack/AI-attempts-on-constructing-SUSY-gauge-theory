import TargetThinRows.Integration
import TargetThinRows.Combination

/-! The two scalar operations are different. One removes the sum of extracted scalars and one corrects the single measured label. -/

namespace TargetThinRows
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume TargetThinNull TargetThinRank Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : ℕ → Type} [∀ s, NormedAddCommGroup (A s)] [∀ s, NormedSpace ℂ (A s)]
    {t : Chain E A} {r : t.Rates} {q : r.Schedule}
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
    {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
    {m n ν h : ℕ} {φ ψ : ℕ → ℕ} {T : Experiment X.R E}

structure Emission (A : Type) [NormedAddCommGroup A] [NormedSpace ℂ A] (k : ℕ+) where
  emit : A →ₗ[ℂ] Observable k
  extract : A →ₗ[ℂ] ℂ

namespace Emission
variable {k : ℕ+} (F : Emission (A h) k)

def ren (F : Emission (A h) k) (d : A h) :=
  F.emit d - F.extract d • (1 : Observable k)

theorem undo (a b : A h) (z : ℂ) :
    F.ren b + z • (1 : Observable k) =
      F.emit a - F.ren (a-b) - (F.extract a - z) • (1 : Observable k) := by
  simp only [ren,map_sub,sub_smul]
  abel

end Emission

def total (R : Fin ν → A h) (a : Fin ν → ℂ) : A h := ∑ j, a j • R j

def errorWord (t : Chain E A) (R : Fin ν → A h) (a : Fin ν → ℂ) : A h :=
  ∑ j, a j • t.error h (R j)

theorem array_equation {x : E} {a : Fin ν → ℂ} {R : Fin ν → A h}
    (ha : synthesis (fun j => t.effective h (R j)) a = t.ascend h x) :
    total R a - t.column h (t.ascend h x) = errorWord t R a := by
  rw [← ha]
  change (∑ j, a j • R j) - t.column h (∑ j, a j • t.effective h (R j)) = _
  simp only [map_sum,map_smul,← Finset.sum_sub_distrib,← smul_sub,errorWord,Chain.error]

def Registered (t : Chain E A) (T : Experiment X.R E)
    (F : Emission (A h) (N m n)) (δ : E → ℂ) : Prop :=
  ∀ x, pack X m n (row T x) =
    F.ren (t.column h (t.ascend h x)) + δ x • (1 : Observable (N m n))

theorem literal_split {x : E} {a : Fin ν → ℂ} {R : Fin ν → A h}
    {F : Emission (A h) (N m n)} {δ : E → ℂ}
    (reg : Registered (m := m) (n := n) t T F δ)
    (ha : synthesis (fun j => t.effective h (R j)) a = t.ascend h x) :
    pack X m n (row T x) =
      F.emit (total R a) - F.ren (errorWord t R a) -
        (F.extract (total R a) - δ x) • (1 : Observable (N m n)) := by
  rw [reg x,F.undo (total R a),array_equation ha]

end
end TargetThinRows

#print axioms TargetThinRows.Emission
#print axioms TargetThinRows.Emission.ren
#print axioms TargetThinRows.Emission.undo
#print axioms TargetThinRows.total
#print axioms TargetThinRows.errorWord
#print axioms TargetThinRows.array_equation
#print axioms TargetThinRows.Registered
#print axioms TargetThinRows.literal_split
