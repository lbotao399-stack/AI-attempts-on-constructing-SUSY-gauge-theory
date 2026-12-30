import VryChanging

/-!
# Both layers may vary with the time smoothing and the spatial truncation
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open scoped NNReal
open OsReflection CommonTime FieldReconstruction WordEstimate CommonReconstruction WordShift SlabTransfer
open SlabCoefficients SlabDensity SlabTrace InsertionEstimate
namespace MovingSlabs
variable {T : Theory}

variable {I : Type} {G : I → I → ℂ} {a b : ℕ → SlabDensity.Pair I}
    {E : I → T.U.smooth} {R Q : ℝ} {B : T.U.BorelCalculus} {C : ℝ≥0 → I → I}
    {s : ℝ≥0} {h : ℕ → ℝ≥0}

theorem term_seq (g : Gram E G) (t : ShiftedWords B C E) (r : Retreat C)
    (p : ∀ n, Board G (a n) R) (w : Weak G a)
    (u : 0 < s) (d : ∀ n, 0 < h n) (l : Tendsto (fun n => (h n : ℝ)) atTop (𝓝 0))
    (c : ℂ) (m k : ℕ) (j i : I) :
    CauchySeq (fun n => value G C (summand (a n) s (h n) 0 c m k) j i) := by
  have v := jet_limit B C E t r s u h d l k (atom i)
  have y := jet_limit B C E t r s u h d l m (atom j)
  exact mul_seq (changing g p w
    (x := fun n => side C (SlabDensity.split s m) (h n) m (atom j))
    (y := fun n => side C (SlabDensity.split s k) (h n) k (atom i)) y v) c

theorem density_seq (g : Gram E G) (t : ShiftedWords B C E) (r : Retreat C)
    (p : ∀ n, Board G (a n) R) (w : Weak G a) (f : ∀ n, Board G (b n) Q) (z : Weak G b)
    (u : 0 < s) (d : ∀ n, 0 < h n) (l : Tendsto (fun n => (h n : ℝ)) atTop (𝓝 0))
    (J : ℕ) (j i : I) :
    CauchySeq (fun n => SlabDensity.density G C (a n) (b n) s (h n) J j i) := by
  have eq (n : ℕ) : SlabDensity.density G C (a n) (b n) s (h n) J j i =
      value G C (summand (a n) s (h n) 0 1 0 0) j i +
      ∑ k : Fin (J+1), value G C (summand (b n) s (h n) 0 (signed J k) k (J-k.val)) j i := by
    rw [SlabDensity.density,Fin.sum_univ_succ]
    rfl
  simp only [eq]
  refine (term_seq g t r p w u d l 1 0 0 j i).add ?_
  choose D e using fun k : Fin (J+1) => cauchySeq_tendsto_of_complete
    (term_seq g t r f z u d l (signed J k) k (J-k.val) j i)
  exact (tendsto_finset_sum _ (fun k _ => e k)).cauchySeq

#print axioms MovingSlabs.term_seq
#print axioms MovingSlabs.density_seq
end MovingSlabs
