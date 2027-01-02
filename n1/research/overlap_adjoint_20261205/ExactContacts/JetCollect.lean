import ExactContacts.JetRead

/-!
# Collecting every term of an arbitrary initial table

No assumption of symmetry or sorted support is made on the
initial fields. The collected value of a derivative is the sum
of its distinct list coefficients, even for repeated indices.
-/

noncomputable section
open LatticeGap LatticeDag.Symmetry LatticeDag.OneMap
namespace ExactContacts.Jet

def collect : Module.End ℂ Rows := Finsupp.lmapDomain Raw ℂ sort

theorem collected (F : Rows) : Sorted (collect F) := by
  intro γ h
  obtain ⟨δ,rfl⟩ : γ ∈ Set.range sort :=
    by_contra fun u => Finsupp.mem_support_iff.mp h (Finsupp.mapDomain_notin_range F γ u)
  exact sort_eq (perm δ)

theorem collect_zero {γ : Directions} (t : sort γ ≠ γ) (F : Rows) : collect F γ = 0 :=
  not_ne_iff.mp fun h => t (collected F γ (Finsupp.mem_support_iff.mpr h))

theorem sort_iff (δ γ : Directions) : sort δ = sort γ ↔ δ.Perm γ := by
  refine ⟨fun e => ?_,sort_eq⟩
  exact (perm δ).symm.trans (e.symm ▸ perm γ)

theorem collect_at (F : Rows) (γ : Directions) :
    collect F (sort γ) = ∑ δ ∈ orbit γ, F δ := by
  induction F using Finsupp.induction_linear with
  | zero => simp
  | add F G h k =>
    rw [map_add,Finsupp.add_apply,h,k,← Finset.sum_add_distrib]; rfl
  | single δ P =>
    change (Finsupp.mapDomain sort (Finsupp.single δ P)) (sort γ) = _
    rw [Finsupp.mapDomain_single,Finsupp.single_apply]
    simp only [Finsupp.single_apply,Finset.sum_ite_eq,member,sort_iff]

theorem collect_read {W : Type} [AddCommMonoid W] [Module ℂ W]
    (A : Directions → Raw →ₗ[ℂ] W) (a : ∀ γ δ, γ.Perm δ → A γ = A δ) (F : Rows) :
    Finsupp.lsum ℂ A (collect F) = Finsupp.lsum ℂ A F := by
  rw [collect,Finsupp.lmapDomain_apply,Finsupp.lsum_apply,Finsupp.lsum_apply,
    Finsupp.sum_mapDomain_index (fun _ => map_zero _) (fun _ => map_add _)]
  exact Finset.sum_congr rfl fun γ _ => DFunLike.congr_fun (a _ _ (perm γ)) (F γ)

theorem collect_spread {F : Rows} (h : Sorted F) : collect (spread F) = F := by
  ext1 γ
  by_cases u : sort γ = γ
  · conv_lhs => rw [← u,collect_at]
    calc
      _ = ∑ _δ ∈ orbit γ, share γ • F γ := by
        refine Finset.sum_congr rfl fun δ z => ?_
        rw [spread_apply,sort_eq (member.mp z),share_perm (member.mp z),u]
      _ = F γ := by rw [← Finset.sum_smul,Finset.sum_const,total_share,one_smul]
  rw [collect_zero u]
  exact (not_ne_iff.mp fun e => u (h γ (Finsupp.mem_support_iff.mpr e))).symm

end ExactContacts.Jet
