import WindowLog.Reading

/-! Integrate the resolvent difference entrywise in a fixed eigenbasis. This also identifies its integral on each crossing-row compression. -/
namespace XuGap.WindowLog
noncomputable section
open scoped BigOperators

open ActualPrincipalGramSpectral851 ActualPhysicalWindowResidual851
open Matrix Filter Topology MeasureTheory
open scoped Matrix.Norms.Operator

variable {G : Type} [Fintype G] [DecidableEq G]
    {A C H U V : Matrix G G ℝ} {O : NativeWindowRoster G}
    {M a b q u : ℝ}

open Set

theorem entries (h : A.IsHermitian) (f : ℝ → ℝ) (i j : G) :
    reading h f i j = ∑ k, h.eigenvectorUnitary.val i k * h.eigenvectorUnitary.val j k *
      f (h.eigenvalues k) := by
  rw [reading,Unitary.conjStarAlgAut_apply,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_diagonal,star_eq_conjTranspose,conjTranspose_apply,star_trivial]
  ring

def integrand (A : Matrix G G ℝ) (i j : G) (u : ℝ) :=
  ((1+u)⁻¹ • (1 : Matrix G G ℝ) - (A+u • (1 : Matrix G G ℝ))⁻¹) i j

theorem integral (p : A.PosDef) (i j : G) :
    IntegrableOn (integrand A i j) (Ioi 0) ∧
    (∫ u in Ioi 0, integrand A i j u) = reading p.1 Real.log i j := by
  let w := fun k => p.1.eigenvectorUnitary.val i k * p.1.eigenvectorUnitary.val j k
  let f := fun (k : G) u => w k * scalar (p.1.eigenvalues k) u
  have e : integrand A i j =ᵐ[volume.restrict (Ioi 0)] fun u => ∑ k, f k u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [integrand,reading_difference p (le_of_lt hu),entries]
  have h (k : G) (_ : k ∈ Finset.univ) : Integrable (f k) (volume.restrict (Ioi 0)) :=
    (scalar_integral (p.eigenvalues_pos k)).1.const_mul (w k)
  refine ⟨(integrable_finsetSum _ h).congr e.symm,?_⟩
  rw [integral_congr_ae e,integral_finsetSum _ h,entries]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold f
  rw [integral_const_mul,(scalar_integral (p.eigenvalues_pos k)).2]

end
end XuGap.WindowLog
#print axioms XuGap.WindowLog.entries
#print axioms XuGap.WindowLog.integrand
#print axioms XuGap.WindowLog.integral
