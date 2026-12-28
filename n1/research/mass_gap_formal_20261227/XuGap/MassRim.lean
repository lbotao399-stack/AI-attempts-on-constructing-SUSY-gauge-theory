import XuGap.NullMesh
import XuGap.MassWindows

/-!
# A neighborhood of the entire cone boundary, including the vertex

The boost parameter n and the angular mesh size 1/n are linked.
No transversality of a spectral measure, smooth density on an orbit,
or decomposition into particles is required.
-/
noncomputable section
open Real Filter Set Topology
open scoped InnerProductSpace
namespace XuGap

def futureCap (b : ℝ) := {p : ℝ × Spatial | ‖p.2‖ ≤ p.1 ∧ p.1 ≤ b}

def rimCap (b : ℝ) (n : ℕ) :=
  {p : ℝ × Spatial | p ∈ futureCap b ∧ massSquare p ≤ (b/(n:ℝ)^2)^2}

def aimedCap (n : ℕ) (u : Spatial) (r : ℝ) := {p | downEnergy n u p ≤ r}

theorem future_split (b : ℝ) (n : ℕ) :
    futureCap b ⊆ rimCap b n ∪ (futureCap b ∩ massSlice b n) := by
  intro p hp
  rcases le_or_gt (massSquare p) ((b/(n:ℝ)^2)^2) with h|h
  · exact Or.inl ⟨hp,h⟩
  refine Or.inr ⟨hp,h,?_⟩
  have h₁ : 0 ≤ p.1 := (norm_nonneg _).trans hp.1
  exact (sub_le_self _ (sq_nonneg _)).trans (pow_le_pow_left₀ h₁ hp.2 _)

theorem centered_down {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 < b)
    {p : ℝ × Spatial} (hp : p ∈ rimCap b n) (u : Spatial) :
    downEnergy n u p ≤ downEnergy n u (‖p.2‖,p.2) + b/n := by
  have h1 : 0 ≤ p.1-‖p.2‖ := sub_nonneg.mpr hp.1.1
  have hs : (p.1-‖p.2‖)^2 ≤ massSquare p := by
    unfold massSquare
    nlinarith [mul_nonneg h1 (norm_nonneg p.2)]
  have hm := le_of_sq_le_sq (hs.trans hp.2) (by positivity : 0 ≤ b/(n:ℝ)^2)
  have ha : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : 0 < (n:ℝ) := by positivity
  have h2 : (p.1-‖p.2‖)*(n:ℝ)^2 ≤ b := (le_div_iff₀ (by positivity)).mp hm
  have h3 : p.1-‖p.2‖ ≤ b :=
    (le_mul_of_one_le_right h1 (one_le_pow₀ ha)).trans h2
  have eq : downEnergy n u p - downEnergy n u (‖p.2‖,p.2) =
      ((p.1-‖p.2‖)*(n:ℝ)^2+(p.1-‖p.2‖))/(2*n) := by
    simp only [downEnergy]
    field_simp
    ring
  rw [add_comm,← sub_le_iff_le_add,eq]
  exact (div_le_div_of_nonneg_right (add_le_add h2 h3) (by positivity)).trans_eq
    (by rw [← two_mul]; field_simp; ring)

theorem rim_cover {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 < b) :
    rimCap b n ⊆ ⋃ i : SkyBin n, aimedCap n (skyAxis n i) (3*b/n) := by
  intro p hp
  have h : ∃ i : SkyBin n, downEnergy n (skyAxis n i) (‖p.2‖,p.2) ≤ 2*b/n := by
    rcases (norm_nonneg p.2).eq_or_lt with h|h
    · refine ⟨skyCode n pole pole_norm,?_⟩
      rw [norm_eq_zero.mp h.symm]
      simp only [downEnergy,norm_zero,inner_zero_left,sub_zero,mul_zero,add_zero,
        zero_div]
      positivity
    have ht : (‖p.2‖,p.2) ∈ puncturedBand b := ⟨h,hp.1.1.trans hp.1.2,rfl⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (sky_cover hn b ht)
    exact ⟨i,hi⟩
  obtain ⟨i,hi⟩ := h
  refine mem_iUnion.mpr ⟨i,?_⟩
  exact (centered_down hn hb hp _).trans ((add_le_add hi le_rfl).trans_eq (by ring))

theorem rim_count {n : ℕ} (hn : 0 < n) :
    (Fintype.card (SkyBin n) : ℝ) ≤ 27*(n:ℝ)^3 := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [sky_count]
  push_cast
  exact (pow_le_pow_left₀ (by positivity) (show 2*(n:ℝ)+1 ≤ 3*n by linarith) 3).trans_eq
    (by ring)

#print axioms XuGap.future_split
#print axioms XuGap.centered_down
#print axioms XuGap.rim_cover
#print axioms XuGap.rim_count
end XuGap
