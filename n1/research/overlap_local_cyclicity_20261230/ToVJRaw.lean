import ToVJClaim
import OddFaces

/-! One finite probe is evaluated on the same Euclidean hierarchy as the original word. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open GoT GoT.Theory OsReflection FieldReconstruction
namespace GapWords
variable {T : Theory} {L P : Type} {R : Alphabet L} {M : Motion R}

theorem basic_shift (A : Chart T M P) (t : ℝ) (a : L) (u : basic A a) :
    basic A (M.move (time t) a) := by
  obtain ⟨p,f,hf,rfl⟩ := u
  exact ⟨p,_,OddLocal.compact_tr _ hf _,A.shift _ _ _⟩

theorem probe_single (A : Chart T M P) (h : List L → ℂ) (D : Probes T L)
    (p : P) (g : SpaceTest) (n : ℕ) (f : Test) (c : ℂ)
    (a : ∀ k, D.letters n (A.label p) g k = [A.letter p f])
    (z : ∑ k, D.coeff n (A.label p) g k = c)
    (i : Word R) (w : List L) (t : ℝ) :
    probeValue M h D (A.label p) g i w t n =
      c * h (reflected R i.val ++ A.letter p (Deriv.tr (time t) f) :: w) := by
  unfold probeValue
  simp only [a,OsReflection.translate,List.map_cons,List.map_nil,A.shift,List.singleton_append]
  rw [← Finset.sum_mul,z]

theorem rescale {c : ℂ} (k : c ≠ 0) (d : ℝ → SpaceTest →ₗ[ℂ] ℂ) (τ : ℝ) (f : Test) :
    (∫ t : ℝ, if 0 < t ∧ t < τ then d t (spatialSlice t f) else 0) =
      ∫ t : ℝ, if 0 < t ∧ t < τ then c * d t (spatialSlice t (c⁻¹ • f)) else 0 := by
  refine integral_congr_ae (Eventually.of_forall ?_)
  intro t
  dsimp only
  split
  · rw [spatialSlice,spatialSlice,map_smul,map_smul,map_smul,smul_eq_mul,mul_inv_cancel_left₀ k]
  rfl

#print axioms GapWords.basic_shift
#print axioms GapWords.probe_single
#print axioms GapWords.rescale
end GapWords
