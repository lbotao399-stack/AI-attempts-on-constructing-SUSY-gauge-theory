import SectorGap.QuarticWords

/-! # The remaining ordering estimate with corrected coefficients -/

noncomputable section
open GoT LatticeGap LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered Filter
namespace SectorGap.LocalOrder.Quartic

variable {tr : Trajectory} (R : Renormalization tr)

theorem four_sites (tr : Trajectory) (i : ℕ) : ∀ᶠ N in atTop, 4 ≤ tr.size i N := by
  filter_upwards [(tr.sites_unbounded i).eventually_ge_atTop 4] with N hN
  exact_mod_cast hN

theorem bridge :
    ContactIsLower (↑(Label.dim 12)) R (scalar R) (transform R 1) (meanO (transform R 1)) := by
  refine ⟨fun _ => 0,Eventually.of_forall fun i 𝓥 n δ M η h𝓥 _ he => ?_⟩
  refine (four_sites tr i).mono fun N hn w hw => ?_
  change ‖LatticeGap.Xi.corrA R i N w - corrAO (transform R 1) i N w‖ ≤ η
  rw [through_twelve R i N hn w (fun p hp => h𝓥 _ (hw.label p hp)),sub_self,norm_zero]
  exact he.le

def High (i N : ℕ) (w : Word) : Prop :=
  ∃ p ∈ w, ∃ γ ∈ (R.ren i N p.1).support,
    p.1 ∉ Label.dim (12 + 2*γ.length) ∧ R.ren i N p.1 γ ∉ polyDim 12

theorem high_iff (i N : ℕ) (w : Word) :
    High R i N w ↔ ∃ p ∈ w, ∃ γ, R.ren i N p.1 γ ∉ polyDim 12 := by
  constructor
  · rintro ⟨p,h,γ,_,_,d⟩
    exact ⟨p,h,γ,d⟩
  rintro ⟨p,h,γ,d⟩
  refine ⟨p,h,γ,Finsupp.mem_support_iff.mpr (fun e => d (e.symm ▸ zero_mem _)),?_,d⟩
  intro u
  apply d
  simpa only [Nat.add_sub_cancel] using R.ren_dim i N _ _ u γ

def Residual (G : Set Label) : Prop :=
  ∃ r : Finset Label → ℕ, ∀ᶠ i in atTop, ∀ (𝓥 : Finset Label) (n : ℕ) (δ M η : ℝ),
    (∀ V ∈ 𝓥, V ∈ G) → 0 < δ → 0 < η →
    ∀ᶠ N in atTop, ∀ w, Plain tr i 𝓥 n (r 𝓥) δ M w → High R i N w →
      ‖LatticeGap.Xi.corrA R i N w - corrAO (transform R 1) i N w‖ ≤ η

theorem residual_iff (G : Set Label) :
    ContactIsLower G R (scalar R) (transform R 1) (meanO (transform R 1)) ↔ Residual R G := by
  constructor
  · rintro ⟨r,e⟩
    exact ⟨r,e.mono fun i hi 𝓥 n δ M η h𝓥 hd he =>
      (hi 𝓥 n δ M η h𝓥 hd he).mono fun _ hN w hw _ => hN w hw⟩
  rintro ⟨r,e⟩
  refine ⟨r,e.mono fun i hi 𝓥 n δ M η h𝓥 hd he => ?_⟩
  filter_upwards [four_sites tr i,hi 𝓥 n δ M η h𝓥 hd he] with N hn hN w hw
  by_cases h : High R i N w
  · exact hN w hw h
  rw [high_iff] at h
  push_neg at h
  change ‖LatticeGap.Xi.corrA R i N w - corrAO (transform R 1) i N w‖ ≤ η
  rw [correlations R i N hn w h,sub_self,norm_zero]
  exact he.le

end SectorGap.LocalOrder.Quartic

#print axioms SectorGap.LocalOrder.Quartic.four_sites
#print axioms SectorGap.LocalOrder.Quartic.bridge
#print axioms SectorGap.LocalOrder.Quartic.high_iff
#print axioms SectorGap.LocalOrder.Quartic.residual_iff
