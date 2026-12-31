import SectorGap.ContactCenter
import SectorGap.ContactHigh
import LatticeDag.Split.Fields.Refl1
import LatticeGap.Checks.Dim
import LatticeGap.Checks.Traj

/-!
# The bridge for low fields on the original finite lattices

At all allowed masses the true vacuum is nonzero. Through weight eight
the result holds even on a two-site torus. Through eleven it holds once
the torus has three sites in each direction. A residual word must contain
a high-weight coefficient of the actual renormalization map.
-/

noncomputable section
open GoT LatticeGap LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered
open Filter
namespace SectorGap.LocalOrder
variable {tr : Trajectory} (R : Renormalization tr)

theorem agreement (i N : ℕ) (w : Word) (h : ∀ p ∈ w, p.1 ∈ Label.dim 8) :
    Xi.corrA R i N w = corrAO R i N w :=
  correlation R i N (LatticeDag.Split.vac_ne tr i N) w h

theorem bridge :
    ContactIsLower (↑(Label.dim 8)) R (scalar R) R (meanO R) :=
  low_bridge R (Eventually.of_forall fun i =>
    Eventually.of_forall fun N => LatticeDag.Split.vac_ne tr i N)

theorem massless_bridge (A : Renormalization (massless tr)) :
    ContactIsLower (↑(Label.dim 8)) A (meanScalar A) A (meanO A) :=
  bridge A

theorem covered {k : ℕ} (hk : k ≤ 8) (i N : ℕ) (w : Word)
    (h : ∀ p ∈ w, p.1 ∈ Label.dim k) :
    Xi.corrA R i N w = corrAO R i N w :=
  agreement R i N w (fun p hp => labelDim_mono hk (h p hp))

theorem fine (tr : Trajectory) (i : ℕ) : ∀ᶠ N in atTop, 3 ≤ tr.size i N := by
  filter_upwards [(tr.sites_unbounded i).eventually_ge_atTop 3] with N hN
  exact_mod_cast hN

theorem fine_agreement (i N : ℕ) (hn : 3 ≤ tr.size i N) (w : Word)
    (h : ∀ p ∈ w, p.1 ∈ Label.dim 11) :
    Xi.corrA R i N w = corrAO R i N w :=
  of_removed R i N (LatticeDag.Split.vac_ne tr i N) w
    (fun p hp => high_smear R i N hn (h p hp) p.2)

theorem fine_bridge :
    ContactIsLower (↑(Label.dim 11)) R (scalar R) R (meanO R) := by
  refine ⟨fun _ => 0,Eventually.of_forall fun i 𝓥 n δ M η h𝓥 _ he => ?_⟩
  refine (fine tr i).mono fun N hn w hw => ?_
  change ‖Xi.corrA R i N w - corrAO R i N w‖ ≤ η
  rw [fine_agreement R i N hn w (fun p hp => h𝓥 _ (hw.label p hp)),sub_self,norm_zero]
  exact he.le

theorem located (i N : ℕ) {V : Label} {γ : List (Fin 4)}
    (h : R.ren i N V γ ∉ polyDim 11) :
    γ ∈ (R.ren i N V).support ∧ V ∉ Label.dim (11 + 2*γ.length) := by
  refine ⟨Finsupp.mem_support_iff.mpr (fun e => h (e.symm ▸ zero_mem _)),fun d => h ?_⟩
  simpa only [Nat.add_sub_cancel] using R.ren_dim i N _ V d γ

theorem by_coefficients (i N : ℕ) (hn : 3 ≤ tr.size i N) (w : Word)
    (h : ∀ p ∈ w, ∀ γ, R.ren i N p.1 γ ∈ polyDim 11) :
    Xi.corrA R i N w = corrAO R i N w := by
  refine of_removed R i N (LatticeDag.Split.vac_ne tr i N) w (fun p hp => ?_)
  unfold Renormalization.smear Finsupp.sum
  apply removed_sum
  intro x
  apply Removed.smul
  apply removed_sum
  intro γ
  apply Removed.smul
  exact high_poly hn x (tr.a N) le_rfl (h p hp γ)

/-- Keep the original uniformity in the number of fields. -/
def WithHigh (G : Set Label) : Prop :=
  ∃ r : Finset Label → ℕ, ∀ᶠ i in atTop, ∀ (𝓥 : Finset Label) (n : ℕ) (δ M η : ℝ),
    (∀ V ∈ 𝓥, V ∈ G) → 0 < δ → 0 < η →
    ∀ᶠ N in atTop, ∀ w, Plain tr i 𝓥 n (r 𝓥) δ M w →
      (∃ p ∈ w, ∃ γ, R.ren i N p.1 γ ∉ polyDim 11) → ‖Xi.corrA R i N w - corrAO R i N w‖ ≤ η

theorem residual (G : Set Label) :
    ContactIsLower G R (scalar R) R (meanO R) ↔ WithHigh R G := by
  constructor
  · rintro ⟨r,e⟩
    exact ⟨r,e.mono fun i hi 𝓥 n δ M η h𝓥 hd he =>
      (hi 𝓥 n δ M η h𝓥 hd he).mono fun _ hN w hw _ => hN w hw⟩
  rintro ⟨r,e⟩
  refine ⟨r,e.mono fun i hi 𝓥 n δ M η h𝓥 hd he => ?_⟩
  filter_upwards [fine tr i,hi 𝓥 n δ M η h𝓥 hd he] with N hn hN w hw
  by_cases h : ∃ p ∈ w, ∃ γ, R.ren i N p.1 γ ∉ polyDim 11
  · exact hN w hw h
  push_neg at h
  change ‖Xi.corrA R i N w - corrAO R i N w‖ ≤ η
  rw [by_coefficients R i N hn w h,sub_self,norm_zero]
  exact he.le

end SectorGap.LocalOrder

#print axioms SectorGap.LocalOrder.agreement
#print axioms SectorGap.LocalOrder.bridge
#print axioms SectorGap.LocalOrder.massless_bridge
#print axioms SectorGap.LocalOrder.covered
#print axioms SectorGap.LocalOrder.fine
#print axioms SectorGap.LocalOrder.fine_agreement
#print axioms SectorGap.LocalOrder.fine_bridge
#print axioms SectorGap.LocalOrder.located
#print axioms SectorGap.LocalOrder.by_coefficients
#print axioms SectorGap.LocalOrder.residual
