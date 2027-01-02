import Su2Block.Precision

/-! The exact Gaussian equation on every polynomial, with the original right insertion order and no division by a gauge-dependent vacuum. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable [NeZero n] (s : ℝ)

theorem gaussian_contact {k : ℕ} (f : Fin k → Test (Slot n)) (u z : Test (Slot n)) :
    gaussian n s (blade (extendTest f u (z ᵥ* ((s:ℂ) • charge (n:=n))))) =
      (z ⬝ᵥ u) * gaussian n s (blade f) -
      ∑ j, (z ⬝ᵥ f j) * gaussian n s (blade (Function.update f j u)) := by
  have hsk : Skew (orderedMatrix ((s:ℂ) • charge (n:=n))) := by
    intro i j
    rw [ordered_scale,Matrix.smul_apply,Matrix.smul_apply,skew_lifted_charge n i j,smul_neg]
  have h := contact_all _ (orderRows f) hsk (orderRow u) (orderRow z)
  rw [← ordered_vec,← ordered_extend,ordered_dot] at h
  simp only [← ordered_update] at h
  have d (j : Fin k) : orderRow z ⬝ᵥ orderRows f j = z ⬝ᵥ f j := ordered_dot _ _
  simp only [gaussian_read,d] at h ⊢
  exact h

theorem gaussian_contract (z : Test (Slot n)) (a : Bra (Slot n)) :
    gaussian n s (raw (z ᵥ* ((s:ℂ) • charge (n:=n))) a) = gaussian n s (remove z a) := by
  suffices (gaussian n s).comp (raw (z ᵥ* ((s:ℂ) • charge (n:=n)))) =
      (gaussian n s).comp (remove z) from DFunLike.congr_fun this a
  apply blade_ext
  intro k f
  simp only [LinearMap.comp_apply]
  cases k with
  | zero =>
    rw [blade_nil,remove_empty,map_zero]
    let g : Fin 0 → Test (Slot n) := fun j => j.elim0
    rw [← blade_nil g,raw_apply,← blade_snoc,gaussian_read]
    have h := slot_even n
    rw [Nat.even_iff] at h
    exact word_empty_degree _ _ (by omega)
  | succ k =>
    obtain ⟨g,u,rfl⟩ : ∃ (g : Fin k → Test (Slot n)) (u : Test (Slot n)), f = Fin.snoc g u :=
      ⟨Fin.init f, f (Fin.last k), (Fin.snoc_init_self f).symm⟩
    rw [exterior_contact,raw_apply,blade_snoc,← Occupied.blade_append,map_sub,map_sum]
    simp only [map_smul,smul_eq_mul]
    exact gaussian_contact s g u z

theorem gaussian_right {t : ℝ} (ht : 0 < t) (a : Bra (Slot n)) (u : Test (Slot n)) :
    gaussian n t (a * gen u) =
      -(t:ℂ)⁻¹ * gaussian n t (CliffordAlgebra.contractRight a (contactForm n u)) := by
  let z := u ᵥ* (-charge⁻¹ : Op n)
  have he : (-(t:ℂ)⁻¹ • z) ᵥ* ((t:ℂ) • charge (n:=n)) = u := by
    rw [Matrix.vecMul_smul]
    dsimp only [z]
    have hx : ∀ A : Op n, u ᵥ* ((t:ℂ) • A) = (t:ℂ) • u ᵥ* A := by
      intro A
      funext i
      simp [Matrix.vecMul,dotProduct,Finset.mul_sum,mul_left_comm,mul_comm,mul_assoc]
    rw [Matrix.vecMul_vecMul,Matrix.mul_smul,hx,smul_smul,inverse_charge,← neg_neg (charge (n:=n) * charge),
      ← Matrix.neg_mul,charge_inverse,Matrix.vecMul_neg,Matrix.vecMul_one,
      neg_mul,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ht.ne'),neg_smul,one_smul,neg_neg]
  have h := gaussian_contract t (-(t:ℂ)⁻¹ • z) a
  rw [he,raw_apply,map_smul,LinearMap.smul_apply,map_smul,smul_eq_mul] at h
  exact h

end XuGap.Su2Construction.Block
end
