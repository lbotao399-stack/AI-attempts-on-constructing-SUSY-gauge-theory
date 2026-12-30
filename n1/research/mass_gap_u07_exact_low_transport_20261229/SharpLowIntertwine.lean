import XuGap.SharpLowDiagonal

/-!
# Scalar spectral multipliers respect both kinds of symmetry

An additive intertwiner may conjugate complex scalars, since every
multiplier here is real. The two diagonalizations may be unrelated.
-/

noncomputable section
open LinearMap
namespace XuGap.SharpLow

variable {E E' ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [Fintype ι] [Fintype κ]
    (S : E ≃+ E') (hr : ∀ (t : ℝ) x, S ((t:ℂ) • x) = (t:ℂ) • S x)
    (b : OrthonormalBasis ι ℂ E) (e : ι → ℝ)
    (b' : OrthonormalBasis κ ℂ E') (e' : κ → ℝ)
    {D : E →ₗ[ℂ] E} {D' : E' →ₗ[ℂ] E'}
    (hd : D.IsSymmetric) (he : ∀ i, D (b i) = (e i : ℂ) • b i)
    (hd' : D'.IsSymmetric) (he' : ∀ i, D' (b' i) = (e' i : ℂ) • b' i)
    (h : ∀ x, S (D x) = D' (S x))
include hr hd he hd' he' h

theorem intertwine (f : ℝ → ℝ) (x : E) :
    S (multiplier b e f x) = multiplier b' e' f (S x) := by
  rw [← atom_sum b x,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h1 := atom_eigen b e he i x
  have h2 : D' (S (atom b i x)) = (e i : ℂ) • S (atom b i x) := by
    rw [← h,h1,hr]
  rw [eigenspace b e _ hd he h1,hr,eigenspace b' e' _ hd' he' h2]

#print axioms XuGap.SharpLow.intertwine

end XuGap.SharpLow
