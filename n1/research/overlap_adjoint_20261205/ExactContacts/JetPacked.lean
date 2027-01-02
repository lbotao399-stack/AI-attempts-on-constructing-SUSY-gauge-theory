import ExactContacts.JetCost
import ExactContacts.JetShift

/-! # Collecting the input preserves the spatial and chiral actions -/

noncomputable section
open LatticeGap LatticeDag.Symmetry LatticeDag.OneMap
open LatticeCharacter Recon.Quarter OrderedIndex
namespace ExactContacts.Jet

theorem same_sign {γ δ : Directions} (μ : Fin 4) (h : γ.Perm δ) :
    sign μ γ = sign μ δ := by rw [sign,sign,h.count_eq]

variable {tr : Trajectory} {R : Renormalization tr}

theorem packed_covariant (h : Covariant R) : Covariant (packed R) := by
  constructor
  · intro μ V
    funext i N
    apply Finsupp.ext
    intro γ
    change (packed R).ren i N (lrefl μ V) γ =
      sign μ γ • refl μ ((packed R).ren i N V γ)
    by_cases u : sort γ = γ
    · rw [← u,packed_row,packed_row,map_sum,Finset.smul_sum,sign_sort]
      exact Finset.sum_congr rfl fun δ z => by
        rw [coefficient_refl h,same_sign μ (member.mp z)]
    rw [packed_zero _ _ _ _ u,packed_zero _ _ _ _ u,map_zero,smul_zero]
  intro V
  funext i N
  apply Finsupp.ext
  intro γ
  change (packed R).ren i N (lpar V) γ = par ((packed R).ren i N V γ)
  by_cases u : sort γ = γ
  · rw [← u,packed_row,packed_row,map_sum]
    exact Finset.sum_congr rfl fun _ _ => coefficient_par h _ _ _ _
  rw [packed_zero _ _ _ _ u,packed_zero _ _ _ _ u,map_zero]

theorem packed_aligned (h : Aligned R) : Aligned (packed R) := by
  intro i N V γ
  by_cases u : sort γ = γ
  · rw [← u,packed_row,packed_row,map_sum]
    exact Finset.sum_congr rfl fun _ _ => h _ _ _ _
  rw [packed_zero _ _ _ _ u,packed_zero _ _ _ _ u,map_zero]

theorem packed_plane (h : QuarterCovariant R) : PlaneLaw (packed R) := by
  intro ρ σ r i N V γ
  let e := Equiv.swap ρ σ
  rw [packed_row,packed_row,map_sum,Finset.smul_sum]
  refine Finset.sum_bij' (fun δ _ => δ.map e) (fun δ _ => δ.map e.symm)
    (fun _ a => member.mpr ((member.mp a).map e)) ?_ ?_ ?_ ?_
  · intro δ a
    apply member.mpr
    change δ ∈ orbit (γ.map e) at a
    simpa using (member.mp a).map e.symm
  · intro δ _; simp
  · intro δ _; simp
  intro δ d
  rw [plane_row h r,same_sign σ ((member.mp d).map (Equiv.swap ρ σ))]

end ExactContacts.Jet
