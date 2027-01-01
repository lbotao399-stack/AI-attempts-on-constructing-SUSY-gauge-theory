import TargetGenerationSeeds.Monomials

/-! Keep the full complement of the centered projection. Every element of its kernel is spanned by the projected remainders of ordered monomials. -/

namespace TargetGenerationSeeds
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology
open TargetProductBridge
open TargetGenerationWords TargetBareDifferences
open scoped SchwartzMap ContDiff
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R} {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare}
  {ref : (Field → ℂ) →ₗ[ℂ] Bare} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {π : X.R →ₗ[ℂ] V}
variable {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W : Word X.R → ℂ} {W' : Word V → ℂ}
variable {F : Seeds} {A : ℕ → Set V} {M : Submodule ℂ V} {L : Bare →ₗ[ℂ] V}
  {s : V →ₗ[ℂ] TargetBareDifferences.Pair} {D' : Fin 4 → V →ₗ[ℂ] V}
open TargetBareClover (reference project maps project_range project_idem)
open TargetLabelMotion (Index reduce remainder)
variable {K : Submodule ℂ V} {a : Words.SmearedLaws W'}
def off : Bare →ₗ[ℂ] Bare := LinearMap.id - project maps

def extra (l : List Letter) : Bare := off (monomial l)

theorem off_in (x) : project maps (off x) = 0 := by
  change project maps (x - project maps x) = 0
  rw [map_sub,project_idem,sub_self]

theorem off_fixed {x : Bare} (e : project maps x = 0) : off x = x := by
  change x - project maps x = x
  simp [e]

theorem extra_span : Submodule.span ℂ (Set.range extra) = LinearMap.ker (project maps) := by
  have eq : Set.range extra = off '' Set.range monomial := by
    rw [← Set.range_comp]
    rfl
  rw [eq,← Submodule.map_span,monomials_span,Submodule.map_top]
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact off_in x
  · exact fun x hx => ⟨x,off_fixed hx⟩

theorem off_all (g : ∀ l, L (extra l) ∈ K) (x : Bare) : L (off x) ∈ K := by
  have i : LinearMap.ker (project maps) ≤ K.comap L := by
    rw [← extra_span]
    exact Submodule.span_le.mpr fun _ ⟨l,h⟩ => h ▸ g l
  exact i (show off x ∈ LinearMap.ker (project maps) from off_in x)

theorem split_all (g : ∀ l, L (extra l) ∈ K)
    (c : ∀ l : Index, L (reference (TargetReconstruction.unit l.val)) ∈ K)
    (x : Bare) : L x ∈ K := by
  obtain ⟨u,h⟩ := project_range maps x
  have e := TargetBareClover.cancel (remainder u)
  rw [map_sub,sub_eq_zero] at e
  have center : L (project maps x) ∈ K := by
    rw [← h,e,TargetLabelMotion.expand,map_sum,map_sum]
    exact K.sum_mem fun i _ => by rw [map_smul,map_smul];exact K.smul_mem _ (c i)
  have sum : off x + project maps x = x := sub_add_cancel x _
  exact sum ▸ by rw [map_add];exact K.add_mem (off_all g x) center

end
end TargetGenerationSeeds

#print axioms TargetGenerationSeeds.off
#print axioms TargetGenerationSeeds.extra
#print axioms TargetGenerationSeeds.off_in
#print axioms TargetGenerationSeeds.off_fixed
#print axioms TargetGenerationSeeds.extra_span
#print axioms TargetGenerationSeeds.off_all
#print axioms TargetGenerationSeeds.split_all
