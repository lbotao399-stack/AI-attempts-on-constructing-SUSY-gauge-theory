import Su2Network.Taylor

/-! The iterated Fréchet derivative symmetrizes the ordered tensor. Repetitions survive each permutation with the correct multiplicity. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Network
open XuGap.Su2Construction.Scalar
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable {d : Window} {F : Chart n → ℂ} {b c : ℝ} {k : ℕ}

/-- One unit coordinate of the simultaneous adjoint rotation on a positive link. -/
def basis (a : Label n) : Chart n := Pi.single a 1

theorem basis_same (a : Label n) : basis a a = 1 := by simp [basis]

theorem basis_diff {a e : Label n} (h : e ≠ a) : basis a e = 0 := by
  simp [basis,h]

theorem power_basis (E : Expansion d F b c) (v : Fin k → Label n) :
    power E k (fun j => basis (v j)) = coefficient E ⟨k,v⟩ := by
  rw [power_apply,Fintype.sum_eq_single v]
  · simp [basis_same]
  intro w hw
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (basis_diff hi),mul_zero]

def vertex (F : Chart n → ℂ) (v : Fin k → Label n) : ℂ :=
  iteratedFDeriv ℂ k F 0 (fun j => basis (v j))

theorem vertex_permutations (E : Expansion d F b c) (v : Fin k → Label n) :
    vertex F v = ∑ σ : Equiv.Perm (Fin k), coefficient E ⟨k,v ∘ σ⟩ := by
  rw [vertex,(power_series E).iteratedFDeriv_eq_sum_of_completeSpace]
  exact Finset.sum_congr rfl fun σ _ => power_basis E (v ∘ σ)

def permute (σ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin k → Label n) where
  toFun v := v ∘ σ
  invFun v := v ∘ σ.symm
  left_inv v := by funext i; simp [Function.comp_apply]
  right_inv v := by funext i; simp [Function.comp_apply]

theorem permute_fee (g : Words n → ℝ)
    (hg : ∀ (v : Fin k → Label n) (σ : Equiv.Perm (Fin k)), g ⟨k,v ∘ σ⟩ = g ⟨k,v⟩)
    (E : Expansion d F b c) (σ : Equiv.Perm (Fin k)) :
    (∑ v : Fin k → Label n, ‖coefficient E ⟨k,v ∘ σ⟩‖ * g ⟨k,v⟩) =
      ∑ v : Fin k → Label n, ‖coefficient E ⟨k,v⟩‖ * g ⟨k,v⟩ := by
  refine Eq.trans ?_ (Equiv.sum_comp (permute (n:=n) σ) (fun v => ‖coefficient E ⟨k,v⟩‖ * g ⟨k,v⟩))
  exact Finset.sum_congr rfl fun v _ => congrArg (‖coefficient E ⟨k,v ∘ σ⟩‖ * ·) (hg v σ).symm

theorem vertex_fee (g : Words n → ℝ) (hp : ∀ w, 0 ≤ g w)
    (hg : ∀ (v : Fin k → Label n) (σ : Equiv.Perm (Fin k)), g ⟨k,v ∘ σ⟩ = g ⟨k,v⟩)
    (E : Expansion d F b c) :
    (∑ v : Fin k → Label n, ‖vertex F v‖ * g ⟨k,v⟩) ≤
      (k.factorial:ℝ) * ∑ v : Fin k → Label n, ‖coefficient E ⟨k,v⟩‖ * g ⟨k,v⟩ := by
  apply le_trans (b:=∑ v : Fin k → Label n,
    ∑ σ : Equiv.Perm (Fin k), ‖coefficient E ⟨k,v ∘ σ⟩‖ * g ⟨k,v⟩)
  · apply Finset.sum_le_sum
    intro v _
    rw [vertex_permutations E,← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (norm_sum_le _ _) (hp _)
  rw [Finset.sum_comm]
  simp_rw [permute_fee g hg E]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  exact le_rfl

end XuGap.Su2Construction.Network
end
