import EbTJet
import EbTAction

/-! The discrete coefficient limit equals the usual Hamiltonian
commutator formula, including its exact signs and binomial weights. -/
noncomputable section
open Filter Topology Set
open scoped NNReal InnerProductSpace
open GoT GoT.Theory FieldReconstruction ChiralValues WordEstimate OsReflection
open WordShift SlabTransfer SlabCoefficients SlabDensity
namespace SlabTrace
variable {T : Theory} {I : Type} {B : T.U.BorelCalculus}
variable {E : I → T.U.smooth} {C : ℝ≥0 → I → I} {G : I → I → ℂ}

theorem single (g : ShiftedWords B C E) (r : Retreat C) (a : Gram E G)
    {b : Pair I} {F : T.H →L[ℂ] T.H} (f : Acts E b F) {s : ℝ≥0} (u : 0 < s)
    {h : ℕ → ℝ≥0} (d : ∀ n, 0 < h n) (p : Tendsto (fun n => (h n : ℝ)) atTop (𝓝 0))
    (c : ℂ) (m k : ℕ) (j i : I) :
    Tendsto (fun n => value G C (summand b s (h n) 0 c m k) j i)
      atTop (𝓝 (c * ⟪jet B s m (E j),F (jet B s k (E i))⟫_ℂ)) := by
  have v := jet_limit B C E g r s u h d p k (atom i)
  have w := jet_limit B C E g r s u h d p m (atom j)
  rw [read_atom] at v w
  have e (x y : I →₀ ℂ) : form G y (b.A x) =
      ⟪(WordEstimate.read E y : T.H),F (WordEstimate.read E x)⟫_ℂ := by
    rw [f]
    exact (gram a y (b.A x)).symm
  simp only [value,summand,e]
  exact (w.inner (𝕜 := ℂ) ((F.continuous.tendsto _).comp v)).const_mul c

theorem density_limit : DensityClaim := by
  intro T B I C E G g r a b t F L f l s u h d p J j i
  have z (n : ℕ) : density G C b t s (h n) J j i =
      value G C (summand b s (h n) 0 1 0 0) j i +
      ∑ k : Fin (J+1), value G C (summand t s (h n) 0 (signed J k) k (J-k.val)) j i := by
    rw [density,Fin.sum_univ_succ]
    rfl
  simp only [z,evaluate]
  apply Tendsto.add
  · simpa only [one_mul] using single g r a f u d p 1 0 0 j i
  · apply tendsto_finset_sum
    intro k _
    exact single g r a l u d p (signed J k) k (J-k.val) j i

#print axioms SlabTrace.single
#print axioms SlabTrace.density_limit
end SlabTrace
