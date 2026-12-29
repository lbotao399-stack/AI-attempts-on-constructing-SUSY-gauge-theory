import XuGap.Sprint26Transition

/-!
# An exact two-column test on the original stationary graph

Remove the graph of the regular occupied columns first. The only remaining
test uses the old minus kernel as domain. It does not require the new
kernel, a perturbed inverse or a preselected four-frame.
-/
noncomputable section
namespace XuGap.Sprint26
open scoped InnerProductSpace
open Submodule Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

variable {A P H F : Submodule ℂ E} {C : E →ₗ[ℂ] E} {c s d : ℝ}

/-- Plus directions orthogonal to the graph columns with zero A reading. -/
def receiver (P F A : Submodule ℂ E) : Submodule ℂ E := (F ⊓ Aᗮ)ᗮ ⊓ P

/-- On a ∈ A ⊆ minus, the plus reading of a + Ca uses only Ca. -/
def response (P F A : Submodule ℂ E) (C : E →ₗ[ℂ] E) : Submodule ℂ E :=
  (A.map C).map (pr (receiver P F A))

theorem response_le (P F A : Submodule ℂ E) (C : E →ₗ[ℂ] E) :
    response P F A C ≤ receiver P F A := by
  rintro _ ⟨x, _, rfl⟩
  exact pr_mem _ _

theorem regular_rank (lift : ∀ a ∈ A, a + C a ∈ F)
    (off : ∀ a ∈ A, C a ∈ Aᗮ) :
    finrank ℂ A + finrank ℂ ↥(F ⊓ Aᗮ) = finrank ℂ F := by
  have e : F.map (pr A) = A := by
    refine le_antisymm (read_le _ _) (fun a ha => ?_)
    exact ⟨a + C a, lift a ha, by rw [map_add, pr_self ha, pr_zero.mpr (off a ha), add_zero]⟩
  have r := read_rank F A
  rwa [e] at r

/-- Exact elimination, even away from the threshold. -/
theorem response_missing (minus : A ≤ Pᗮ) (lift : ∀ a ∈ A, a + C a ∈ F)
    (off : ∀ a ∈ A, C a ∈ Aᗮ) :
    (response P F A C)ᗮ ⊓ receiver P F A = Fᗮ ⊓ P := by
  rw [response, read_missing]
  ext y
  constructor
  · rintro ⟨hy, hr, hp⟩
    refine ⟨(F.mem_orthogonal y).mpr ?_, hp⟩
    intro x hx
    let a := pr A x
    have ha : a ∈ A := pr_mem _ _
    have hz : x - (a + C a) ∈ F ⊓ Aᗮ := by
      refine ⟨F.sub_mem hx (lift a ha), pr_zero.mp ?_⟩
      rw [map_sub, map_add, pr_self ha, pr_zero.mpr (off a ha), add_zero]
      exact sub_self _
    have e := ((F ⊓ Aᗮ).mem_orthogonal y).mp hr _ hz
    have u := ((A.map C).mem_orthogonal y).mp hy (C a) ⟨a, ha, rfl⟩
    have v := inner_eq_zero_symm.mp ((P.mem_orthogonal a).mp (minus ha) y hp)
    rwa [inner_sub_left, inner_add_left, u, v, add_zero, sub_zero] at e
  · rintro ⟨hf, hp⟩
    refine ⟨((A.map C).mem_orthogonal y).mpr ?_, orthogonal_le inf_le_left hf, hp⟩
    rintro _ ⟨a, ha, rfl⟩
    have e := (F.mem_orthogonal y).mp hf _ (lift a ha)
    have v := inner_eq_zero_symm.mp ((P.mem_orthogonal a).mp (minus ha) y hp)
    rwa [inner_add_left, v, zero_add] at e

theorem response_count (minus : A ≤ Pᗮ) (lift : ∀ a ∈ A, a + C a ∈ F)
    (off : ∀ a ∈ A, C a ∈ Aᗮ) (regular : (F ⊓ Pᗮ) ⊓ Aᗮ = ⊥) :
    finrank ℂ (response P F A C) + finrank ℂ ↥(F ⊓ Pᗮ) = finrank ℂ A ∧
    finrank ℂ (response P F A C) + finrank ℂ ↥(Fᗮ ⊓ P) = finrank ℂ (receiver P F A) := by
  have v := finrank_add_inf_finrank_orthogonal (response_le P F A C)
  rw [response_missing minus lift off] at v
  refine ⟨?_, v⟩
  have z : (F ⊓ Aᗮ) ⊓ Pᗮ = ⊥ := by rw [inf_right_comm, regular]
  have q := signed_index P (F ⊓ Aᗮ)
  rw [z, finrank_bot] at q
  have r := regular_rank lift off
  have w := signed_index P F
  unfold receiver at v
  omega

/-- At a genuine old six/two point this is a two-to-six test. Its image
rank is exactly the loss in each sector. The map uses only H, C and P. -/
theorem graph_six_two (hc : ∀ x, C x ∈ Hᗮ) (ch : ∀ x, C (pr H x) = C x)
    (hd : 0 ≤ d) (lt : d < c) (hs : 0 ≤ s) (cs : c^2 + s^2 = 1)
    (gap : ∀ z ∈ (H ⊓ Pᗮ)ᗮ ⊓ Pᗮ, c * ‖z‖ ≤ ‖pr Hᗮ z‖)
    (dif : ∀ x : E, ‖pr (graph H C) x - pr H x‖ ≤ d * ‖x‖)
    (six : finrank ℂ ↥(Hᗮ ⊓ P) = 6) (two : finrank ℂ ↥(H ⊓ Pᗮ) = 2) :
    let F := graph H C
    let A := H ⊓ Pᗮ
    let r := finrank ℂ (response P F A C)
    finrank ℂ (receiver P F A) = 6 ∧
    r = finrank ℂ (lost (Hᗮ ⊓ P) (Fᗮ ⊓ P)) ∧
    r + finrank ℂ ↥(Fᗮ ⊓ P) = 6 ∧ r + finrank ℂ ↥(F ⊓ Pᗮ) = 2 ∧
    (r = 2 ↔ F ⊓ Pᗮ = ⊥) ∧ (r = 0 ↔ finrank ℂ ↥(F ⊓ Pᗮ) = 2) := by
  have lift : ∀ a ∈ H ⊓ Pᗮ, a + C a ∈ graph H C :=
    fun a ha => (graph_mem_iff ch _).mpr ⟨a, ha.1, rfl⟩
  have off : ∀ a ∈ H ⊓ Pᗮ, C a ∈ (H ⊓ Pᗮ)ᗮ :=
    fun a _ => orthogonal_le inf_le_left (hc a)
  have g := (transition_floors hd lt hs cs gap dif).2
  have reg := read_injective (amplitude_data hd lt).1 g
  obtain ⟨u, v⟩ := response_count inf_le_right lift off reg
  obtain ⟨_, a, b, _, _⟩ := six_two_loss hd lt hs cs gap dif (graph_rank hc ch) six two
  dsimp only
  rw [← Submodule.finrank_eq_zero]
  omega

end XuGap.Sprint26
end

#print axioms XuGap.Sprint26.receiver
#print axioms XuGap.Sprint26.response
#print axioms XuGap.Sprint26.response_le
#print axioms XuGap.Sprint26.regular_rank
#print axioms XuGap.Sprint26.response_missing
#print axioms XuGap.Sprint26.response_count
#print axioms XuGap.Sprint26.graph_six_two
