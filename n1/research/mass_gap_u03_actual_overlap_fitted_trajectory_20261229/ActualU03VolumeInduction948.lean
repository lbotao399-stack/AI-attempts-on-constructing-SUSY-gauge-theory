import Mathlib

/-! Original (123.5)–(123.6) scalar volume induction. Same
unnormalized partition transported across shared tuned steps; the
larger displaced real interval returns via the analytic bound. -/
noncomputable section
namespace XuGap.ActualU03VolumeInduction948
open Set

theorem deficit_choice (θ S M η A0:ℝ) (hθ:1/S<θ) :
    ∃ A:ℝ,A≥A0 ∧ A≥0 ∧ M+A≥0 ∧
      θ*(M+A)>M+η+A/S := by
  let a:ℝ:=max (max A0 0) (max (-M) (((1-θ)*M+η+1)/(θ-1/S)))
  have h1:A0≤a:= (le_max_left _ _).trans (le_max_left _ _)
  have h2:0≤a:= (le_max_right _ _).trans (le_max_left _ _)
  have h3:-M≤a:= (le_max_left _ _).trans (le_max_right _ _)
  have h4:((1-θ)*M+η+1)/(θ-1/S)≤a:=(le_max_right _ _).trans (le_max_right _ _)
  have e:0<θ-1/S:=sub_pos.mpr hθ
  have e':(1-θ)*M+η+1≤a*(θ-1/S):=(div_le_iff₀ e).mp h4
  rw [mul_sub,←mul_div_assoc,mul_one] at e'
  exact ⟨a,h1,h2,by linarith,by nlinarith⟩

theorem all_period_lower (D:ℕ→ℝ→ℝ) (V:ℕ→ℝ) (S θ M η A:ℝ)
    (hS:0<S) (hV:∀ i,0<V i) (hVol:∀ i,V (i+1)=S*V i)
    (hMargin:θ*(M+A)>M+η+A/S)
    (h0:∃ y∈Icc (-(1/8):ℝ) (1/8),Real.exp (-A*V 0)≤|D 0 y|)
    (hTransfer:∀ i y,y∈Icc (-(1/8):ℝ) (1/8)→
      ∃ t∈Icc (-(1/4):ℝ) (1/4),Real.exp (-η*V (i+1))*|D i y|≤|D (i+1) t|)
    (hAnalytic:∀ i,(∀ y∈Icc (-(1/8):ℝ) (1/8),|D i y|<Real.exp (-A*V i))→
      ∀ t∈Icc (-(1/4):ℝ) (1/4),|D i t|≤Real.exp ((M-θ*(M+A))*V i)) :
    ∀ i,∃ y∈Icc (-(1/8):ℝ) (1/8),Real.exp (-A*V i)≤|D i y| := by
  intro i
  induction i with
  | zero=>exact h0
  | succ i ih=>
    by_contra hn
    push_neg at hn
    obtain ⟨y,hy,hyl⟩:=ih
    obtain ⟨t,ht,hTl⟩:=hTransfer i y hy
    have hAupper:=hAnalytic (i+1) hn t ht
    have hLower : Real.exp (-(η+A/S)*V (i+1))≤|D (i+1) t| := by
      have he:-(η+A/S)*V (i+1)=-η*V (i+1)+(-A*V i) := by rw [hVol]; field_simp [hS.ne']; ring
      rw [he,Real.exp_add]
      exact (mul_le_mul_of_nonneg_left hyl (Real.exp_nonneg _)).trans hTl
    have hExp:=Real.exp_le_exp.mp (hLower.trans hAupper)
    nlinarith [mul_pos (sub_pos.mpr hMargin) (hV (i+1))]

end XuGap.ActualU03VolumeInduction948
end
#print axioms XuGap.ActualU03VolumeInduction948.deficit_choice
#print axioms XuGap.ActualU03VolumeInduction948.all_period_lower
