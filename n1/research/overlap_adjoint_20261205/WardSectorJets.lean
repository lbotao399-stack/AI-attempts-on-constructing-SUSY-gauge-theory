import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# A single numerical solution for the sector Ward equations

Real coordinates allow conjugation and reflected order reversal.
The rows are finite but the set of rows need not be countable.
There is no integrability assumption on the individual higher jets.
The extension is algebraic. Positivity and continuity are not asserted.
-/
noncomputable section
open MeasureTheory
namespace WardSectorJets

variable {Ω ι R G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Extend integration once, keeping every integrable linear combination. -/
theorem extend_integral (μ : Measure Ω) :
    ∃ L : (Ω → ℝ) →ₗ[ℝ] ℝ, ∀ f, Integrable f μ → L f = ∫ x, f x ∂μ := by
  let U : Submodule ℝ (Ω → ℝ) := {
    carrier := {f | Integrable f μ}
    zero_mem' := integrable_zero _ _ _
    add_mem' := fun {_ _} hf hg => Integrable.add hf hg
    smul_mem' := fun c _ hf => Integrable.smul c hf }
  let I : U →ₗ[ℝ] ℝ := {
    toFun := fun f => ∫ x, f.val x ∂μ
    map_add' := fun f g => integral_add (show Integrable f.val μ from f.property)
      (show Integrable g.val μ from g.property)
    map_smul' := fun c _ => integral_smul c _ }
  obtain ⟨L,hL⟩ := I.exists_extend
  exact ⟨L,fun f hf => DFunLike.congr_fun hL (⟨f,hf⟩ : U)⟩

/-- Each coordinate of a local differential equation uses a finite list. -/
def operator (s : R → Finset ι) (a : R → ι → ℝ) :
    (ι → ℝ) →ₗ[ℝ] (R → ℝ) where
  toFun u r := ∑ i ∈ s r, a r i * u i
  map_add' := by
    intro u v
    funext r
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro c u
    funext r
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem simultaneous (μ : Measure Ω) (w : Ω → ι → ℝ) :
    ∃ u : ι → ℝ, ∀ (s : Finset ι) (a : ι → ℝ),
      Integrable (fun x => ∑ i ∈ s, a i * w x i) μ →
      (∑ i ∈ s, a i * u i) = ∫ x, ∑ i ∈ s, a i * w x i ∂μ := by
  obtain ⟨L,h⟩ := extend_integral μ
  refine ⟨fun i => L (fun x => w x i),fun s a hi => ?_⟩
  rw [← h _ hi]
  have e : (fun x => ∑ i ∈ s, a i * w x i) =
      ∑ i ∈ s, a i • (fun x => w x i) := by
    funext x
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [e,map_sum]
  simp only [map_smul,smul_eq_mul]

/-- Only each complete row has to be integrable. The null set may depend on it. -/
theorem centered [IsProbabilityMeasure μ] (w : Ω → ι → ℝ)
    (s : R → Finset ι) (a : R → ι → ℝ) (b : R → ℝ)
    (eq : ∀ r, ∀ᵐ x ∂μ, operator s a (w x) r = b r)
    (single : Set ι) (hi : ∀ i ∈ single, Integrable (fun x => w x i) μ)
    (mean : ∀ i ∈ single, (∫ x, w x i ∂μ) = 0) :
    ∃ u, operator s a u = b ∧ ∀ i ∈ single, u i = 0 := by
  obtain ⟨u,hu⟩ := simultaneous μ w
  refine ⟨u,?_,?_⟩
  · funext r
    have h : (fun x => ∑ i ∈ s r, a r i * w x i) =ᵐ[μ] (fun _ => b r) := eq r
    exact (hu (s r) (a r) ((integrable_const _).congr h.symm)).trans
      ((integral_congr_ae h).trans (by simp))
  intro i h
  simpa only [Finset.sum_singleton,one_mul,mean i h] using
    hu {i} (fun _ => 1) (by simpa only [Finset.sum_singleton,one_mul] using hi i h)

variable [Group G] [Fintype G]

/-- A linear action on the entire list space, over the reals, is sufficient.
No action or invariant state in an individual vacuum is needed. -/
theorem equivariant [IsProbabilityMeasure μ] (w : Ω → ι → ℝ)
    (s : R → Finset ι) (a : R → ι → ℝ) (b : R → ℝ)
    (eq : ∀ r, ∀ᵐ x ∂μ, operator s a (w x) r = b r)
    (single : Set ι) (hi : ∀ i ∈ single, Integrable (fun x => w x i) μ)
    (mean : ∀ i ∈ single, (∫ x, w x i ∂μ) = 0)
    (ρ : G →* Module.End ℝ (ι → ℝ)) (σ : G →* Module.End ℝ (R → ℝ))
    (cov : ∀ g u, operator s a (ρ g u) = σ g (operator s a u))
    (fixed : ∀ g, σ g b = b)
    (closed : ∀ g u, (∀ i ∈ single, u i = 0) → ∀ i ∈ single, ρ g u i = 0) :
    ∃ v, operator s a v = b ∧ (∀ i ∈ single, v i = 0) ∧ ∀ g, ρ g v = v := by
  obtain ⟨u,hu,h0⟩ := centered w s a b eq single hi mean
  refine ⟨(Fintype.card G : ℝ)⁻¹ • ∑ g, ρ g u,?_,?_,?_⟩
  · have h : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [map_smul,map_sum]
    simp only [cov,hu,fixed,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℝ,
      inv_smul_smul₀ h]
  · intro i h
    simp only [Pi.smul_apply,Finset.sum_apply,fun g => closed g u h0 i h,
      Finset.sum_const_zero,smul_zero]
  intro g
  rw [map_smul,map_sum]
  congr 1
  refine Fintype.sum_bijective (g * ·) (Group.mulLeft_bijective g) _ _ ?_
  intro k
  rw [map_mul,Module.End.mul_apply]

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- A degree n component on a momentum plane. A negative budget keeps none. -/
def truncate (h : ℝ) (n : ℕ) (x : V) := if (n : ℝ) ≤ h then x else 0

/-- For each homogeneous output, the map includes the linear momentum
substitution and multiplication by the degree k profile factor. -/
theorem homogeneous (k n : ℕ) (h : ℝ) (P : V →ₗ[ℝ] W) (x : V) :
    truncate h (n+k) (P x) = P (truncate (h-k) n x) := by
  simp only [truncate,Nat.cast_add,le_sub_iff_add_le]
  split <;> simp

omit [Module ℝ V] in
/-- Eliminating a raised equation direction restores exactly the missing band. -/
theorem restored (n j : ℕ) (h : ℝ) (x : V) :
    truncate (h + 2*(j:ℝ)) n x - truncate h n x =
      if h < n ∧ (n:ℝ) ≤ h + 2*(j:ℝ) then x else 0 := by
  have hle : h ≤ h + 2*(j:ℝ) := le_add_of_nonneg_right
    (mul_nonneg (by norm_num) (Nat.cast_nonneg j))
  by_cases low : (n:ℝ) ≤ h
  · simp [truncate,low,low.trans hle,not_lt.mpr low]
  simp [truncate,low,lt_of_not_ge low]

#print axioms WardSectorJets.homogeneous
#print axioms WardSectorJets.restored
#print axioms WardSectorJets.equivariant
#print axioms WardSectorJets.extend_integral
#print axioms WardSectorJets.simultaneous
#print axioms WardSectorJets.centered
end WardSectorJets
