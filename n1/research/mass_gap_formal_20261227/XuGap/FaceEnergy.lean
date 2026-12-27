import XuGap.FaceMesh
import XuGap.MassRim

/-!
# A boost from a radial shell to the mass scale

The angular scale follows E/s. On a shell with E comparable
to n*s and mass at most s, the downward boost along one of
the mesh axes has energy at most 9*s/4. The mass restriction
need not be discarded when using covariance.
-/
noncomputable section
open Real Set
open scoped InnerProductSpace
namespace XuGap

theorem face_error {n : ℕ} (hn : 0 < n)
    {s : ℝ} (hs : 0 < s) {y : Spatial} (hy : ‖y‖ ≤ n*s) :
    ∃ i : FaceBin n, (n:ℝ)*(‖y‖-⟪y,faceAxis n i⟫_ℝ) ≤ s/2 := by
  rcases (norm_nonneg y).eq_or_lt with h|h
  · refine ⟨faceCode n pole pole_norm,?_⟩
    rw [norm_eq_zero.mp h.symm]
    simp only [norm_zero,inner_zero_left,sub_zero,mul_zero]
    positivity
  let x := ‖y‖⁻¹ • y
  have hx : ‖x‖ = 1 := by
    rw [show x = ‖y‖⁻¹ • y from rfl,norm_smul,norm_inv,Real.norm_of_nonneg
      (norm_nonneg y),inv_mul_cancel₀ h.ne']
  obtain ⟨i,hi⟩ := face_cover hn x hx
  have hp : (0:ℝ) < n := by positivity
  rw [norm_sub_sq_real,hx,face_unit,le_div_iff₀ (by positivity : 0 < (n:ℝ)^2)] at hi
  have he : (n:ℝ)^2*(1-⟪x,faceAxis n i⟫_ℝ) ≤ 1/2 := by linarith
  have hy' : ⟪y,faceAxis n i⟫_ℝ = ‖y‖*⟪x,faceAxis n i⟫_ℝ := by
    rw [← real_inner_smul_left,show x = ‖y‖⁻¹ • y from rfl,smul_inv_smul₀ h.ne']
  refine ⟨i,?_⟩
  rw [hy']
  apply le_of_mul_le_mul_left _ hp
  linarith [mul_le_mul_of_nonneg_left he h.le]

theorem shell_defect {n : ℕ} {s : ℝ} (hs : 0 < s)
    {p : ℝ × Spatial} (hc : ‖p.2‖ ≤ p.1) (hl : (n:ℝ)*s/2 < p.1)
    (hm : massSquare p ≤ s^2) :
    (n:ℝ)*(p.1-‖p.2‖) ≤ 2*s := by
  have h := mul_le_mul_of_nonneg_right hl.le (sub_nonneg.mpr hc)
  unfold massSquare at hm
  apply le_of_mul_le_mul_right _ hs
  linarith [mul_nonneg (norm_nonneg p.2) (sub_nonneg.mpr hc)]

theorem shell_boost {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 < s)
    {p : ℝ × Spatial} (hc : p ∈ futureCap (n*s)) (hl : (n:ℝ)*s/2 < p.1)
    (hm : massSquare p ≤ s^2) :
    ∃ i : FaceBin n, downEnergy n (faceAxis n i) p ≤ 9*s/4 := by
  have h := shell_defect hs hc.1 hl hm
  obtain ⟨i,hi⟩ := face_error hn hs (hc.1.trans hc.2)
  have hu := (abs_le.mp (abs_real_inner_le_norm p.2 (faceAxis n i))).2
  rw [face_unit,mul_one] at hu
  have e : (p.1+⟪p.2,faceAxis n i⟫_ℝ)/n ≤ 2*s := by
    rw [div_le_iff₀ (by positivity : (0:ℝ)<n)]
    linarith [hc.1,hc.2]
  refine ⟨i,?_⟩
  unfold downEnergy
  linarith

def massRange (s : ℝ) (I : Set ℝ) (b : ℝ) :=
  {p : ℝ × Spatial | p ∈ futureCap b ∧ massSquare p ≤ s^2 ∧ massSquare p ∈ I}

theorem massRange_cover {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 < s) (I : Set ℝ) :
    massRange s I (n*s) ⊆ massRange s I (n*s/2) ∪
      ⋃ i : FaceBin n, massRange s I (n*s) ∩ aimedCap n (faceAxis n i) (3*s) := by
  intro p hp
  rcases le_or_gt p.1 ((n:ℝ)*s/2) with h|h
  · exact Or.inl ⟨⟨hp.1.1,h⟩,hp.2⟩
  obtain ⟨i,hi⟩ := shell_boost hn hs hp.1 h hp.2.1
  exact Or.inr (mem_iUnion.mpr ⟨i,hp,hi.trans (by linarith)⟩)

#print axioms XuGap.face_error
#print axioms XuGap.shell_defect
#print axioms XuGap.shell_boost
#print axioms XuGap.massRange_cover
end XuGap
