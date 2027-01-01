import TargetGenerationWords.Witnesses

/-! Regard a list of spectators as a function of the whole interior word. Truncating the domain discards only tuples that will never be tested. -/

namespace TargetGenerationWords
noncomputable section
open Filter Paper TargetReconstruction
open TargetBareDifferences (diffTest moves)
open scoped ComplexConjugate Topology SchwartzMap
variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {W : Word V → ℂ} {M : Submodule ℂ V} {U : Set Space}
    {F G : Context V → ℂ}
variable {d : Fin 4 → V →ₗ[ℂ] V} {A : ℕ → Set V}
variable {p s : Word V} {x : V} {f : Test} {K : Submodule ℂ (Word V → ℂ)}
open scoped Classical
def safe {α : Type} (U : Set Space) (w : Word α) := future w ∧ Beside U w

def row {α : Type} (T : Word α → ℂ) (U : Set Space) (w v : Word α) :=
  if located U v then T (v ++ w) else 0

theorem same_row {α : Type} {T : Word α → ℂ} {w v : Word α} (d : located U v) :
    row T U w v = T (v ++ w) := if_pos d

theorem separate_inside {w v : Word V} (b : Beside U w) (a : located U v) :
    Disjoined (v ++ w) :=
  at_front b (M := ⊤) ⟨a.1,fun _ _ => Submodule.mem_top,a.2⟩

def evaluate {α : Type} (e : α × Test) (E : SumOf α) : (Word α → ℂ) →ₗ[ℂ] ℂ where
  toFun r := r [e] - (E.map fun t => t.1 * r t.2).sum
  map_add' r s := by
    simp only [Pi.add_apply,mul_add,List.sum_map_add]
    ring
  map_smul' z r := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sub]
    have e : ∀ t : ℂ × Word α, t.1 * (z * r t.2) = z * (t.1 * r t.2) :=
      fun t => mul_left_comm _ _ _
    simp only [e,List.sum_map_mul_left]

theorem observe {e : V × Test} {E : SumOf V}
    (a : located U [e]) (b : ∀ t ∈ E, Inside M U t.2) (w : Word V) :
    evaluate e E (row W U w) = W (e :: w) - (E.map fun t => t.1 * W (t.2 ++ w)).sum := by
  change row W U w [e] - (E.map fun t => t.1 * row W U w t.2).sum = _
  rw [same_row a]
  congr 2
  exact List.map_congr_left fun t ht => congrArg (t.1 * ·)
    (same_row ⟨(b t ht).1,(b t ht).2.2⟩)

end
end TargetGenerationWords

#print axioms TargetGenerationWords.safe
#print axioms TargetGenerationWords.row
#print axioms TargetGenerationWords.same_row
#print axioms TargetGenerationWords.separate_inside
#print axioms TargetGenerationWords.evaluate
#print axioms TargetGenerationWords.observe
