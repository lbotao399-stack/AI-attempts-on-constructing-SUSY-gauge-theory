import XuGap.SharpLowGraph
import XuGap.SharpLowDiagonal

/-!
# Closed certificates for a spectral multiplier

Diagonalization provides one witness. A competing witness need not use
orthogonal summands or know the multiplicities. Its columns resolve the
identity into eigenvectors, and that alone fixes the output.
-/

noncomputable section
open LinearMap Set
namespace XuGap.SharpLow

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype ι]
    (f : ℝ → ℝ)

abbrev Pieces (ι E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  ι → ℝ × ℝ × (E →L[ℂ] E)

def Witness (A T : E →L[ℂ] E) (z : Pieces ι E) : Prop :=
  (∀ i, f (z i).1 = (z i).2.1 ∧ ∀ x, A ((z i).2.2 x) = ((z i).1 : ℂ) • (z i).2.2 x) ∧
  (∀ x, ∑ i, (z i).2.2 x = x) ∧ (∀ x, T x = ∑ i, ((z i).2.1 : ℂ) • (z i).2.2 x)

theorem witness_closed (h : IsClosed {p : ℝ × ℝ | f p.1 = p.2}) :
    IsClosed {p : (E →L[ℂ] E) × (E →L[ℂ] E) × Pieces ι E | Witness f p.1 p.2.1 p.2.2} := by
  let X := (E →L[ℂ] E) × (E →L[ℂ] E) × Pieces ι E
  have hs (i : ι) : IsClosed {p : X | f (p.2.2 i).1 = (p.2.2 i).2.1} := by
    exact h.preimage (f := fun p : X => ((p.2.2 i).1,(p.2.2 i).2.1)) (by unfold X; fun_prop)
  unfold Witness
  simp only [setOf_and,setOf_forall]
  refine (isClosed_iInter fun i => (hs i).inter
    (isClosed_iInter fun x => isClosed_eq ?_ ?_)).inter
      ((isClosed_iInter fun x => isClosed_eq ?_ continuous_const).inter
        (isClosed_iInter fun x => isClosed_eq ?_ ?_))
  all_goals fun_prop

variable [FiniteDimensional ℂ E]
    (b : OrthonormalBasis ι ℂ E) (e : ι → ℝ)
    {A : E →ₗ[ℂ] E} (ha : A.IsSymmetric) (he : ∀ i, A (b i) = (e i : ℂ) • b i)

include he ha in
theorem witness_iff (T : E →L[ℂ] E) :
    (∃ z : Pieces ι E, Witness f A.toContinuousLinearMap T z) ↔
      (multiplier b e f).toContinuousLinearMap = T := by
  constructor
  · rintro ⟨z,hz,hs,ht⟩
    apply ContinuousLinearMap.ext
    intro x
    change multiplier b e f x = T x
    rw [ht]
    conv_lhs => rw [← hs x]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← (hz i).1]
    exact eigenspace b e f ha he ((hz i).2 x)
  · rintro rfl
    refine ⟨fun i => (e i,f (e i),(atom b i).toContinuousLinearMap),
      fun i => ⟨rfl,atom_eigen b e he i⟩,atom_sum b,?_⟩
    intro x
    change multiplier b e f x = ∑ i, (f (e i) : ℂ) • atom b i x
    calc
      _ = multiplier b e f (∑ i, atom b i x) := by rw [atom_sum]
      _ = _ := by
        rw [map_sum]
        exact Finset.sum_congr rfl (fun i _ => eigenspace b e f ha he (atom_eigen b e he i x))

#print axioms XuGap.SharpLow.Pieces
#print axioms XuGap.SharpLow.Witness
#print axioms XuGap.SharpLow.witness_closed
#print axioms XuGap.SharpLow.witness_iff

end XuGap.SharpLow
