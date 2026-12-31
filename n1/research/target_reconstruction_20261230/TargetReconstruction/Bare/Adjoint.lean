import TargetReconstruction.Bare.Nodes
import TargetReconstruction.Bare.AdjointAux1
import TargetReconstruction.Bare.AdjointAux2

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap ComplexConjugate
noncomputable section

namespace BareAdjoint

lemma scalar {τ : Anti} (h : IsAdjoint τ) (r : ℂ) :
    τ (algebraMap ℂ Gluinos r) = algebraMap ℂ Gluinos (conj r) := by
  simpa only [Algebra.smul_def, mul_one, h.one] using map_smulₛₗ τ r (1 : Gluinos)

lemma entry (e : Point × Fin 4) (i j : Fin 2) :
    (fun U : Links => algebraMap ℂ Gluinos ((U e).val i j)) ∈ Bare :=
  Algebra.subset_adjoin (Or.inl ⟨(e,i,j), rfl⟩)

lemma conj_entry (e : Point × Fin 4) (i j : Fin 2) :
    (fun U : Links => algebraMap ℂ Gluinos (conj ((U e).val i j))) ∈ Bare := by
  have inv (g : SU2) : g.valᴴ = g.val.adjugate := by
    obtain ⟨a,b⟩ := mem_specialUnitaryGroup_iff.mp g.property
    calc
      _ = g.val⁻¹ := (Matrix.inv_eq_left_inv (mem_unitaryGroup_iff'.mp a)).symm
      _ = _ := by rw [Matrix.inv_def, b, Ring.inverse_one, one_smul]
  change (fun U : Links => algebraMap ℂ Gluinos ((U e).valᴴ j i)) ∈ Bare
  simp only [inv, adjugate_fin_two]
  fin_cases i <;> fin_cases j
  · exact entry e 1 1
  · simp
    exact Bare.neg_mem (entry e 1 0)
  · simp
    exact Bare.neg_mem (entry e 0 1)
  · exact entry e 0 0

lemma reflected_entry (x : Point) (l : Fin 4) (i j : Fin 2) :
    (fun U : Links => algebraMap ℂ Gluinos (conj ((pull U (x,l)).val i j))) ∈ Bare := by
  by_cases hl : l = 3
  · have k (g : SU2) : conj ((g⁻¹).val i j) = g.val j i := by
      change conj (conj (g.val j i)) = _
      simp
    simp only [pull, if_pos hl, k]
    exact entry _ j i
  · simp only [pull, if_neg hl]
    exact conj_entry _ i j

lemma stable {τ : Anti} (h : IsAdjoint τ) {f : Links → Gluinos} (hf : f ∈ Bare) :
    (fun U => τ (f (pull U))) ∈ Bare := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with ⟨⟨⟨x,l⟩,i,j⟩, rfl⟩ | ⟨⟨z,α,a⟩, rfl⟩
    · simp only [scalar h]
      exact reflected_entry x l i j
    · simp only [gen_adj h]
      have eq : (fun _ : Links => ∑ b, C b α • bareGluino (flipMatrix *ᵥ z,b,a)) =
          ∑ b, C b α • (fun _ : Links => bareGluino (flipMatrix *ᵥ z,b,a)) := by
        funext U
        simp only [Finset.sum_apply, Pi.smul_apply]
      rw [eq]
      refine Bare.sum_mem fun b _ => Bare.smul_mem ?_ (C b α)
      exact Algebra.subset_adjoin (Or.inr ⟨(flipMatrix *ᵥ z,b,a), rfl⟩)
  | algebraMap r =>
    simp only [Pi.algebraMap_apply, scalar h]
    exact Bare.algebraMap_mem (conj r)
  | add x y _ _ hx hy =>
    simp only [Pi.add_apply, map_add]
    exact Bare.add_mem hx hy
  | mul x y _ _ hx hy =>
    simp only [Pi.mul_apply, h.mul]
    exact Bare.mul_mem hy hx

def theta {τ : Anti} (h : IsAdjoint τ) : Bare →ₛₗ[starRingEnd ℂ] Bare where
  toFun v := ⟨fun U => τ (v.val (pull U)), stable h v.property⟩
  map_add' v w := Subtype.ext (funext fun U => map_add τ (v.val (pull U)) (w.val (pull U)))
  map_smul' r v := Subtype.ext (funext fun U => map_smulₛₗ τ r (v.val (pull U)))

end BareAdjoint

open BareAdjoint in
theorem bareAdjointMap_of (h1 : AngleMatrix) (h2 : AngleEntries) (h3 : AngleGroup) : BareAdjointMap := by
  obtain ⟨τ, h⟩ := exists_adjoint
  refine ⟨theta h, ?_, ?_, ?_⟩
  · intro v v'
    constructor
    · intro hv
      exact Subtype.ext (funext fun U => hv τ h U _ (pulled U))
    · rintro rfl σ k U U' hp
      change τ (v.val (pull U)) = σ (v.val U')
      rw [pull_unique hp]
      exact BareAdjoint.unique h k _
  · intro v
    apply Subtype.ext
    funext U
    change τ (τ (v.val (pull (pull U)))) = v.val U
    rw [pull_sq, involutive h]
  · intro A B A' B' hAB u w v v' hv N hn U U' hp
    obtain ⟨M, hm, _⟩ := h1 A B hAB
    obtain ⟨_, _, σ, s, hs, he⟩ := h2 A B M hAB hm
    have eq := turns_unique hn (h3.2.2.2.1 A B A' B' M u w hm)
    subst N
    change τ (v'.val (pull U)) = turnGluinos (flipMatrix * M * flipMatrix) (liftSpin A' B') (τ (v.val (pull U')))
    rw [hv M hm _ _ (pulled_swap hp σ s hs he), intertwine h u w]

end
end TargetReconstruction
