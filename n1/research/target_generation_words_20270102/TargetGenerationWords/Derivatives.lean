import TargetGenerationWords.Rate
import TargetBareDifferences.TestAction

/-! Derivative descendants use only the smeared insertion identity. No smooth point kernel or continuum differential law is assumed. -/

namespace TargetGenerationWords
noncomputable section
open Filter Paper TargetReconstruction
open TargetBareDifferences (diffTest moves)
open scoped ComplexConjugate Topology SchwartzMap
variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {W : Word V → ℂ} {M : Submodule ℂ V} {U : Set Space}
    {F G : Context V → ℂ}
variable {d : Fin 4 → V →ₗ[ℂ] V} {A : ℕ → Set V}
theorem descended_derivative (a : moves W d) {v : V} (b : generated W M v) (μ : Fin 4) :
    generated W M (d μ v) := by
  refine (generated_iff _).mpr fun f D cf ho sub => ?_
  have t : tsupport (diffTest μ f) ⊆ tsupport f :=
    TargetProductBridge.tsupport_partialDeriv_subset _ _
  have dc : HasCompactSupport (diffTest μ f) := cf.isCompact.of_isClosed_subset (isClosed_tsupport _) t
  refine agrees (scale ((generated_iff _).mp b (diffTest μ f) D dc ho (t.trans sub)) (-1)) ?_
  intro q hq
  have i := single (M := ⊤) (v := v) cf sub Submodule.mem_top
  have p : Disjoined (q.1 ++ (v,f) :: q.2) :=
    by simpa using Lower.Passage.insertWord hq i
  simpa only [read,List.append_assoc,List.cons_append,List.nil_append,neg_one_mul] using
    a q.1 q.2 f v p μ v

def jet (d : Fin 4 → V →ₗ[ℂ] V) (r : List (Fin 4)) (v : V) : V :=
  r.foldr (fun μ x => d μ x) v

def jetSpan (d : Fin 4 → V →ₗ[ℂ] V) (A : ℕ → Set V) : Submodule ℂ V :=
  Submodule.span ℂ {x | ∃ k, ∃ v ∈ A k, ∃ r, x = jet d r v}

theorem descendants (a : moves W d) {v : V} (b : generated W M v)
    (r : List (Fin 4)) : generated W M (jet d r v) := by
  induction r with
  | nil => exact b
  | cons μ _ ih => exact descended_derivative a ih μ

theorem through_jets (s : Words.SmearedLaws W) (a : moves W d)
    (b : ∀ k, ∀ v ∈ A k, generated W M v) {x : V} (m : x ∈ jetSpan d A) :
    generated W M x := by
  refine span s ?_ m
  rintro y ⟨k,v,hv,r,rfl⟩
  exact descendants a (b k v hv) r

end
end TargetGenerationWords

#print axioms TargetGenerationWords.descended_derivative
#print axioms TargetGenerationWords.jet
#print axioms TargetGenerationWords.jetSpan
#print axioms TargetGenerationWords.descendants
#print axioms TargetGenerationWords.through_jets
