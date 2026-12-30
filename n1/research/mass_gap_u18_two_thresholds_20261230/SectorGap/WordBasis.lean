import SectorGap.WordPanel

/-!
# A square system of measurements in a family of scalar tests

Each measurement is an actual member of the family. Linear combinations
are allowed only for the columns. An arbitrary complement to the
measured columns suffices in the client.
-/

noncomputable section
namespace SectorGap.Handoff.Panel
open Module

variable {V I : Type*} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (A : I → V →ₗ[ℂ] ℂ) {d : ℕ}

theorem onto (h : d + finrank ℂ ↥(⨅ i, LinearMap.ker (A i)) = finrank ℂ V) :
    ∃ g : Fin d → I, Function.Surjective (LinearMap.pi fun j => A (g j)) := by
  classical
  let F := fun i => LinearMap.ker (A i)
  obtain ⟨s, hs, hm⟩ := (FiniteRank.exact_test F d).mpr h.le
  let L : V →ₗ[ℂ] (s → ℂ) := LinearMap.pi fun j => A j.1
  have ker : LinearMap.ker L = FiniteRank.cut F s := by
    ext x
    rw [LinearMap.mem_ker]
    constructor
    · intro hx
      exact (Submodule.mem_iInf _).mpr fun j => (Submodule.mem_iInf _).mpr fun hj =>
        LinearMap.mem_ker.mpr (congrFun hx ⟨j,hj⟩)
    · intro hx
      funext j
      exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp
        ((Submodule.mem_iInf _).mp hx j.1) j.2)
  have r := L.finrank_range_add_finrank_ker
  rw [ker] at r
  have u : finrank ℂ (s → ℂ) = s.card := by rw [finrank_pi, Fintype.card_coe]
  have r₁ := (LinearMap.range L).finrank_le
  have eq : Fintype.card s = d := by rw [Fintype.card_coe]; omega
  have allL : Function.Surjective L :=
    LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by omega))
  let e := Fintype.equivFinOfCardEq eq
  refine ⟨fun j => (e.symm j).1, fun c => ?_⟩
  obtain ⟨v, hv⟩ := allL (c ∘ e)
  refine ⟨v, ?_⟩
  funext j
  change L v (e.symm j) = c j
  rw [hv, Function.comp_apply, e.apply_symm_apply]

theorem build (h : d + finrank ℂ ↥(⨅ i, LinearMap.ker (A i)) = finrank ℂ V) :
    ∃ T : Panel V I d, T.Dual A := by
  classical
  obtain ⟨g, hg⟩ := onto A h
  let L : V →ₗ[ℂ] (Fin d → ℂ) := LinearMap.pi (fun j => A (g j))
  have sur : Function.Surjective L := hg
  choose X hX using (show Function.Surjective L from sur)
  let x := fun j => X (fun i => if i = j then 1 else 0)
  have dual (i j) : A (g i) (x j) = if i = j then 1 else 0 :=
    congrFun (hX _) i
  have rank := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_pi,Fintype.card_fin] at rank
  let b := finBasisOfFinrankEq ℂ (LinearMap.ker L)
    (show finrank ℂ (LinearMap.ker L) = finrank ℂ V - d by omega)
  refine ⟨⟨g,x,fun j => (b j : V),?_⟩,dual⟩
  intro v
  let u := ∑ j, L v j • x j
  have hu : v - u ∈ LinearMap.ker L := by
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    funext i
    change L v i = A (g i) u
    simp [u, map_sum, dual]
  let w : LinearMap.ker L := ⟨v-u, hu⟩
  refine ⟨L v,fun j => b.repr w j,?_⟩
  have tail := congrArg (LinearMap.ker L).subtype (b.sum_repr w)
  rw [map_sum] at tail
  simp only [map_smul,Submodule.subtype_apply] at tail
  change v = u + _
  rw [tail]
  change v = u + (v - u)
  abel

#print axioms SectorGap.Handoff.Panel.onto
#print axioms SectorGap.Handoff.Panel.build
end SectorGap.Handoff.Panel
