import Mathlib
namespace XuGap.ActualMagneticReadError
noncomputable section
open scoped BigOperators
variable {I : Type*} [Fintype I]

/-- The true fixed-offset normalized missing-column L² error can
be summed over terminal roots without an L∞ error premise. -/
theorem column_root_l1 (n : ℕ) (hn : Fintype.card I=n^4)
    (e : I→ℂ) (δ:ℝ) (hδ:0≤δ) (h:∑ x, ‖e x‖^2≤δ^2) :
    ∑ x, ‖e x‖ ≤ (n:ℝ)^2*δ := by
  have hh := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ:Finset I) (fun x=>‖e x‖) (fun _=> (1:ℝ))
  simp [hn] at hh
  have hsq : (∑ x,‖e x‖)^2≤((n:ℝ)^2*δ)^2 := by
    calc
      _ ≤ (∑ x,‖e x‖^2)*(n:ℝ)^4 := by simpa [Nat.cast_pow] using hh
      _ ≤ δ^2*(n:ℝ)^4 := mul_le_mul_of_nonneg_right h (by positivity)
      _ = _ := by ring
  exact le_of_sq_le_sq hsq (by positivity)

/-- Exact four-slot telescoping in field scalar order; only one
L² error column is used per term, the other slots use point bounds. -/
theorem four_slot_telescope (a b c d a' b' c' d' : ℂ) (M:ℝ)
    (hM:0≤M) (_ha:‖a‖≤M) (hb:‖b‖≤M) (hc:‖c‖≤M) (hd:‖d‖≤M)
    (ha':‖a'‖≤M) (hb':‖b'‖≤M) (hc':‖c'‖≤M) (_hd':‖d'‖≤M) :
    ‖a*b*c*d-a'*b'*c'*d'‖≤M^3*(‖a-a'‖+‖b-b'‖+‖c-c'‖+‖d-d'‖) := by
  have he : a*b*c*d-a'*b'*c'*d' =
      (a-a')*b*c*d+a'*(b-b')*c*d+a'*b'*(c-c')*d+a'*b'*c'*(d-d') := by ring
  rw [he]
  have h1 : ‖(a-a')*b*c*d‖≤M^3*‖a-a'‖ := by
    simp only [norm_mul]
    calc
      _ ≤ ‖a-a'‖*M*M*M := by gcongr
      _ = _ := by ring
  have h2 : ‖a'*(b-b')*c*d‖≤M^3*‖b-b'‖ := by
    simp only [norm_mul]
    calc
      _ ≤ M*‖b-b'‖*M*M := by gcongr
      _ = _ := by ring
  have h3 : ‖a'*b'*(c-c')*d‖≤M^3*‖c-c'‖ := by
    simp only [norm_mul]
    calc
      _ ≤ M*M*‖c-c'‖*M := by gcongr
      _ = _ := by ring
  have h4 : ‖a'*b'*c'*(d-d')‖≤M^3*‖d-d'‖ := by
    simp only [norm_mul]
    calc
      _ ≤ M*M*M*‖d-d'‖ := by gcongr
      _ = _ := by ring
  calc
    _ ≤ ‖(a-a')*b*c*d+a'*(b-b')*c*d+a'*b'*(c-c')*d‖+‖a'*b'*c'*(d-d')‖ := norm_add_le _ _
    _ ≤ (‖(a-a')*b*c*d+a'*(b-b')*c*d‖+‖a'*b'*(c-c')*d‖)+‖a'*b'*c'*(d-d')‖ :=
      add_le_add_right (norm_add_le _ _) _
    _ ≤ ((‖(a-a')*b*c*d‖+‖a'*(b-b')*c*d‖)+‖a'*b'*(c-c')*d‖)+‖a'*b'*c'*(d-d')‖ :=
      add_le_add_right (add_le_add_right (norm_add_le _ _) _) _
    _ ≤ (M^3*‖a-a'‖+M^3*‖b-b'‖+M^3*‖c-c'‖)+M^3*‖d-d'‖ :=
      add_le_add (add_le_add (add_le_add h1 h2) h3) h4
    _ = _ := by ring

set_option maxHeartbeats 2000000 in
/-- Pair §4: two independent site sums with two slots each, arbitrary
bounded profile/coordinate coefficient. No fictitious pointwise
convergence of rescaled missing columns is required. -/
theorem paired_root_read_error (n:ℕ) (hn:Fintype.card I=n^4)
    (a b c d a' b' c' d':I→ℂ) (w:I→I→ℂ) (M δ K:ℝ)
    (hM:0≤M) (hδ:0≤δ) (hK:0≤K)
    (hw:∀ x y,‖w x y‖≤K)
    (ha:∀ x,‖a x‖≤M) (hb:∀ x,‖b x‖≤M) (hc:∀ x,‖c x‖≤M) (hd:∀ x,‖d x‖≤M)
    (ha':∀ x,‖a' x‖≤M) (hb':∀ x,‖b' x‖≤M) (hc':∀ x,‖c' x‖≤M) (hd':∀ x,‖d' x‖≤M)
    (ea:∑ x,‖a x-a' x‖^2≤δ^2) (eb:∑ x,‖b x-b' x‖^2≤δ^2)
    (ec:∑ x,‖c x-c' x‖^2≤δ^2) (ed:∑ x,‖d x-d' x‖^2≤δ^2) :
    ‖∑ x,∑ y,w x y*(a x*b x*c y*d y-a' x*b' x*c' y*d' y)‖
      ≤4*K*M^3*(n:ℝ)^6*δ := by
  have hA := column_root_l1 n hn (fun x=>a x-a' x) δ hδ ea
  have hB := column_root_l1 n hn (fun x=>b x-b' x) δ hδ eb
  have hC := column_root_l1 n hn (fun x=>c x-c' x) δ hδ ec
  have hD := column_root_l1 n hn (fun x=>d x-d' x) δ hδ ed
  have ht (x y:I) : ‖w x y*(a x*b x*c y*d y-a' x*b' x*c' y*d' y)‖≤
      K*M^3*(‖a x-a' x‖+‖b x-b' x‖+‖c y-c' y‖+‖d y-d' y‖) := by
    rw [norm_mul]
    calc
      _ ≤ K*(M^3*(‖a x-a' x‖+‖b x-b' x‖+‖c y-c' y‖+‖d y-d' y‖)) :=
        mul_le_mul (hw x y) (four_slot_telescope _ _ _ _ _ _ _ _ M hM
          (ha x) (hb x) (hc y) (hd y) (ha' x) (hb' x) (hc' y) (hd' y)) (norm_nonneg _) hK
      _ = _ := by ring
  calc
    _ ≤ ∑ x,∑ y,‖w x y*(a x*b x*c y*d y-a' x*b' x*c' y*d' y)‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _=>norm_sum_le _ _)
    _ ≤ ∑ x,∑ y,K*M^3*(‖a x-a' x‖+‖b x-b' x‖+‖c y-c' y‖+‖d y-d' y‖) :=
      Finset.sum_le_sum fun x _=>Finset.sum_le_sum fun y _=>ht x y
    _ = K*M^3*(n:ℝ)^4*((∑ x,‖a x-a' x‖)+(∑ x,‖b x-b' x‖)+(∑ x,‖c x-c' x‖)+(∑ x,‖d x-d' x‖)) := by
      simp_rw [mul_add,Finset.sum_add_distrib]
      simp only [Finset.sum_const,Finset.card_univ,hn,nsmul_eq_mul,Nat.cast_pow]
      simp_rw [← Finset.mul_sum]
      ring
    _ ≤ K*M^3*(n:ℝ)^4*(((n:ℝ)^2*δ)+((n:ℝ)^2*δ)+((n:ℝ)^2*δ)+((n:ℝ)^2*δ)) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add hA hB) hC) hD) (by positivity)
    _ = _ := by ring

/-- Native terminal sampling scale in Pair §4: n⁴ sites,
all projected columns pointwise O(n⁻²), their L² errors O(n⁻¹). -/
theorem physical_paired_root_read_error (n:ℕ) (hn:Fintype.card I=n^4) (hn0:0<n)
    (a b c d a' b' c' d':I→ℂ) (w:I→I→ℂ) (C E K:ℝ)
    (hC:0≤C) (hE:0≤E) (hK:0≤K)
    (hw:∀ x y,‖w x y‖≤K)
    (ha:∀ x,‖a x‖≤C/(n:ℝ)^2) (hb:∀ x,‖b x‖≤C/(n:ℝ)^2)
    (hc:∀ x,‖c x‖≤C/(n:ℝ)^2) (hd:∀ x,‖d x‖≤C/(n:ℝ)^2)
    (ha':∀ x,‖a' x‖≤C/(n:ℝ)^2) (hb':∀ x,‖b' x‖≤C/(n:ℝ)^2)
    (hc':∀ x,‖c' x‖≤C/(n:ℝ)^2) (hd':∀ x,‖d' x‖≤C/(n:ℝ)^2)
    (ea:∑ x,‖a x-a' x‖^2≤(E/(n:ℝ))^2) (eb:∑ x,‖b x-b' x‖^2≤(E/(n:ℝ))^2)
    (ec:∑ x,‖c x-c' x‖^2≤(E/(n:ℝ))^2) (ed:∑ x,‖d x-d' x‖^2≤(E/(n:ℝ))^2) :
    ‖∑ x,∑ y,w x y*(a x*b x*c y*d y-a' x*b' x*c' y*d' y)‖
      ≤4*K*C^3*E/(n:ℝ) := by
  have h := paired_root_read_error n hn a b c d a' b' c' d' w (C/(n:ℝ)^2) (E/(n:ℝ)) K
    (by positivity) (by positivity) hK hw ha hb hc hd ha' hb' hc' hd' ea eb ec ed
  have he : 4*K*(C/(n:ℝ)^2)^3*(n:ℝ)^6*(E/(n:ℝ))=4*K*C^3*E/(n:ℝ) := by
    have hn' : (n:ℝ)≠0 := by exact_mod_cast hn0.ne'
    field_simp
    ring
  rwa [he] at h

end
end XuGap.ActualMagneticReadError
#print axioms XuGap.ActualMagneticReadError.column_root_l1
#print axioms XuGap.ActualMagneticReadError.four_slot_telescope
#print axioms XuGap.ActualMagneticReadError.paired_root_read_error

#print axioms XuGap.ActualMagneticReadError.physical_paired_root_read_error
