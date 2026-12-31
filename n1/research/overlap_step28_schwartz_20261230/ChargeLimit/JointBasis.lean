import Mathlib.Analysis.InnerProductSpace.JointEigenspace

/-! A finite orthonormal basis subordinate to the joint eigenspaces
of a possibly infinite commuting family of symmetric matrices. -/
noncomputable section
open Module
open scoped InnerProductSpace
namespace ChargeLimit.Vacua
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H]

theorem joint_basis {ι : Type} (T : ι → Module.End ℂ H)
    (ht : ∀ i, (T i).IsSymmetric) (hc : ∀ i j, Commute (T i) (T j)) :
    ∃ e : OrthonormalBasis (Fin (finrank ℂ H)) ℂ H,
      ∀ k i, ∃ z : ℂ, T i (e k) = z • e k := by
  classical
  let V (c : ι → ℂ) := ⨅ i, (T i).eigenspace (c i)
  have hs : (⨆ c, V c) = ⊤ :=
    LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute ht (fun i j _ => hc i j)
  have hk : IsCompactElement (⊤ : Submodule ℂ H) :=
    (Submodule.fg_iff_compact _).mp Module.Finite.fg_top
  obtain ⟨s,h⟩ := CompleteLattice.IsCompactElement.exists_finset_of_le_iSup _ hk V hs.ge
  let U : s → Submodule ℂ H := fun i => V i.val
  have hu : (⨆ i, U i) = ⊤ := by
    apply top_unique
    refine h.trans (iSup_le fun c => iSup_le fun hc => ?_)
    exact le_iSup U (⟨c,hc⟩ : s)
  have ho : OrthogonalFamily ℂ (fun i => U i) (fun i => (U i).subtypeₗᵢ) :=
    (LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces ht).comp
      (f:=fun c : s => c.val) Subtype.val_injective
  have hi : DirectSum.IsInternal U := ho.isInternal_iff.mpr (by rw [hu,Submodule.top_orthogonal_eq_bot])
  refine ⟨hi.subordinateOrthonormalBasis rfl ho,fun k i => ?_⟩
  have he := hi.subordinateOrthonormalBasis_subordinate rfl k ho
  let c := (hi.subordinateOrthonormalBasisIndex rfl k ho).val
  have hl : V c ≤ (T i).eigenspace (c i) := iInf_le (fun j => (T j).eigenspace (c j)) i
  exact ⟨c i,Module.End.mem_eigenspace_iff.mp (hl he)⟩

end ChargeLimit.Vacua
