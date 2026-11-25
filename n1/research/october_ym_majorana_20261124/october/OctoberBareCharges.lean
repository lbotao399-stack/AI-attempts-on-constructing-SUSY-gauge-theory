-- SPDX-License-Identifier: Apache-2.0
import OctoberBareFreezers
set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open YM YM.Bloch YM.Lattice YM.Wilson YM.RG YM.Precision YM.Exterior YM.Stationary YM.Laurent

section algebra
variable {x η : ℝ} {ι α β γ : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]

private theorem box_up (hx : 4 ≤ x) {i j : ℕ} (h : i ≤ j) : x^i ≤ x^j :=
  pow_le_pow_right₀ (by linarith) h

private theorem box_sum (hx : 4 ≤ x) {i j m : ℕ} (hi : i ≤ m) (hj : j ≤ m) :
    x^i+x^j ≤ x^(m+1) := by
  rw [pow_succ]
  have hm : 0 ≤ x^m := pow_nonneg (by linarith) _
  linarith [box_up hx hi,box_up hx hj,mul_le_mul_of_nonneg_left hx hm]

private theorem box_prod (hx : 4 ≤ x) (i j : ℕ) : 4*x^i*x^j ≤ x^(i+j+1) := by
  rw [pow_succ, pow_add]
  have hi : 0 ≤ x^i*x^j := by positivity [show 0 ≤ x by linarith]
  calc
    _ = (x^i*x^j)*4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hx hi

private theorem charge_pay {F : Film ι α β} {K : Film ι β γ}
    {i j : ℕ} (hx : 4 ≤ x) (hs : 0 < η)
    (h : Charges (Slab.basic _) (Slab.basic _) F η (x^i))
    (g : Charges (Slab.basic _) (Slab.basic _) K η (x^j)) :
    Charges (Slab.basic _) (Slab.basic _) (F.pay K) η (x^(i+j+1)) :=
  (h.pay g hs).mono le_rfl (box_prod hx i j)

private theorem charge_add {F K : Film ι α β} {i j m : ℕ} (hx : 4 ≤ x)
    (hi : i ≤ m) (hj : j ≤ m)
    (h : Charges (Slab.basic _) (Slab.basic _) F η (x^i))
    (g : Charges (Slab.basic _) (Slab.basic _) K η (x^j)) :
    Charges (Slab.basic _) (Slab.basic _) (F.plus K) η (x^(m+1)) :=
  (h.plus g).mono le_rfl (box_sum hx hi hj)

private theorem charge_triple {F : Film ι α α} {i : ℕ} (hx : 4 ≤ x) (hs : 0 < η)
    (h : Charges (Slab.basic _) (Slab.basic _) F η (x^i)) :
    Charges (Slab.basic _) (Slab.basic _) (tripleFilm F) η (x^((i+i+1)+i+1)) :=
  charge_pay hx hs (charge_pay hx hs h h) h

private theorem charge_rear {F : Film ι α β} {C : ℝ}
    (h : Charges (Slab.basic _) (Slab.basic _) F η C) :
    Charges (Slab.basic _) (Slab.basic _) F.rear η C := by simpa only [slide_basic] using h.rear

private theorem charge_mass {F : Film ι α β} {C μ : ℝ} (hμ : 0 < μ) (small : μ ≤ 1)
    (h : Charges (Slab.basic _) (Slab.basic _) F η C) (hs : 0 < η) :
    Charges (Slab.basic _) (Slab.basic _) (F.weight ((μ^2:ℝ):ℂ)) η C := by
  apply (h.weight _).mono le_rfl
  rw [Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_of_le_one_left (h.funds hs) (by nlinarith [mul_le_mul_of_nonneg_left small hμ.le])
end algebra

/-- Quantitative analytic bound on all shifted vector and ghost diagrams in the actual
bare determinant. Here x bounds the primitive vertex charges, fiber sizes, and inverse costs. -/
theorem bare_amena_charge {G : Gauge} {H : Jar G} {σ A μ η x : ℝ}
    (hσ : 0 < σ) (fees : H.fees σ A) (bare : H.grey)
    (hμ : 0 < μ) (small : μ ≤ 1) (hs : 0 < η) (hησ : η ≤ σ) (hημ : η ≤ μ / 2^30)
    (hx : 4 ≤ x) (inverse : 2^11/μ^2 ≤ x)
    (matinaBound : Charges (Slab.basic _) (Slab.basic _) (matina G) η (x^1))
    (wilsonBound : Charges (Slab.basic _) (Slab.basic _) H.cast η (x^1))
    (slots : ∀ i, vflux (dasher G i) ≤ x)
    (vectorSize : (Fintype.card (Loc G 1):ℝ) ≤ x) (ghostSize : (Fintype.card (Loc G 0):ℝ) ≤ x) :
    ∀ i j, Firm (η/2) (x^267) (starTrack (amena μ G H.cast i j)) := by
  have hx0 : 0 ≤ x := by linarith
  have hpow (n : ℕ) : 0 ≤ x^n := pow_nonneg hx0 n
  obtain ⟨f0,f1,f2⟩ := bare_complex_freezers hσ fees bare hμ small hησ hημ
  have low : 2/μ^2 ≤ x := le_trans (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg μ)) inverse
  have stone0 : Charges (Slab.basic _) (Slab.basic _) (quarry G) η (x^3) :=
    charge_pay hx hs (charge_rear matinaBound) matinaBound
  have const0 : Charges (Slab.basic _) (Slab.basic _)
      (Film.cardF (ι:=Fslot G) (fun _ : Momentum => ((μ^2:ℝ):ℂ) • (1:CompM (Foot G) (Foot G)))) η (x^1) := by
    apply Charges.current (Poster.web _) (hpow _)
    intro p hp
    apply basic_serial
    rw [flux_cost,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),pow_one]
    exact (mul_le_of_le_one_right (sq_nonneg _) flux_one).trans
      (by nlinarith [mul_le_mul_of_nonneg_left small hμ.le])
  have cinderBound : Charges (Slab.basic _) (Slab.basic _) (cinder G μ) η (x^4) :=
    charge_add hx (by decide : 3 ≤ 3) (by decide : 1 ≤ 3) stone0 const0
  have inv := Freezer.back cinderBound (f0.mono le_rfl low) hs
  have e0 : x+x*x^4*x+(x*x^4*x*x^4+x*x^4*x*x^4+x*x^4)*x ≤ x^13 := by
    have s1 := box_sum hx (by decide : 1 ≤ 11) (by decide : 6 ≤ 11)
    have s2 := box_up hx (by decide : 6 ≤ 11)
    have s3 := box_up hx (by decide : 11 ≤ 12)
    have h12 := mul_le_mul_of_nonneg_left hx (hpow 12)
    calc
      _ = (x^1+x^6)+x^6+2*x^11 := by ring
      _ ≤ x^12+x^11+2*x^11 := by gcongr
      _ ≤ x^12+x^12+2*x^12 := by gcongr
      _ = x^12*4 := by ring
      _ ≤ x^13 := h12
  have chertBound : Charges (Slab.basic _) (Slab.basic _) (chert G μ) η (x^13) :=
    charge_mass hμ small (inv.mono le_rfl e0) hs
  have chiselBound : Charges (Slab.basic _) (Slab.basic _) (chisel G μ) η (x^125) :=
    charge_mass hμ small (charge_triple hx hs (charge_triple hx hs chertBound)) hs
  have coringBound : Charges (Slab.basic _) (Slab.basic _) (coring G μ) η (x^126) :=
    charge_add hx (by decide : 3 ≤ 125) (by decide : 125 ≤ 125) stone0 chiselBound
  have dash (i : Axis) : Charges (Slab.basic _) (Slab.basic _)
      (Film.cardF (ι:=Fslot G) (fun _ : Momentum => dasher G i)) η (x^1) :=
    Charges.current (Poster.web _) (hpow _) (fun _ _ => basic_serial (by simpa using slots i))
  have stonyBound (i : Axis) : Charges (Slab.basic _) (Slab.basic _) (stony G μ i) η (x^129) :=
    charge_pay hx hs (charge_pay hx hs (charge_rear (dash i)) chiselBound) (dash i)
  have graniteBound : Charges (Slab.basic _) (Slab.basic _) (graniteF G μ) η (x^130) := by
    apply (chorePay (List.finRange 4) (fun _ => x^129) (fun i _ => stonyBound i)).mono le_rfl
    have four : ((List.finRange 4).map (fun _ => x^129)).sum = 4*x^129 := by
      simp
      ring
    rw [four,mul_comm 4]
    exact mul_le_mul_of_nonneg_left hx (hpow 129)
  have granaryBound : Charges (Slab.basic _) (Slab.basic _) (granary G H.cast) η (x^4) :=
    charge_add hx (by decide : 1 ≤ 3) (by decide : 3 ≤ 3) wilsonBound
      (charge_pay hx hs matinaBound (charge_rear matinaBound))
  have massifBound : Charges (Slab.basic _) (Slab.basic _) (massif G μ H.cast) η (x^131) :=
    charge_add hx (by decide : 4 ≤ 130) (by decide : 130 ≤ 130) granaryBound graniteBound
  have fig {α : Type} [Fintype α] [DecidableEq α] {F : Film (Fslot G) α α}
      (dim : (Fintype.card α:ℝ) ≤ x) (h : Charges (Slab.basic _) (Slab.basic _) F η (x^131))
      (frozen : Freezer (Slab.basic _) (Slab.basic _) F.tab η x) (i j) :
      Firm (η/2) (x^266) (starTrack (F.figure i j)) := by
    apply (Freezer.figure h frozen hs i j).mono (by positivity) le_rfl
    apply le_trans (mul_le_mul_of_nonneg_right dim (by positivity))
    have b := box_sum hx (by decide : 132 ≤ 264) (by decide : 264 ≤ 264)
    have pay : x*x^131+x*x^131*x*x^131 ≤ x^265 := by
      convert b using 1
      ring
    exact (mul_le_mul_of_nonneg_left pay hx0).trans_eq (by ring)
  intro i j
  have fv := fig vectorSize massifBound (f1.mono le_rfl inverse) i j
  have fg := fig ghostSize (coringBound.mono le_rfl (box_up hx (by decide : 126 ≤ 131)))
    (f2.mono le_rfl inverse) i j
  apply (((Firm.const (by positivity : 0 < η/2) ((↑(1/2:ℝ)):ℂ)).mul fv).sub fg).mono
    (by positivity) le_rfl
  norm_num
  have b := box_sum hx (by decide : 266 ≤ 266) (by decide : 266 ≤ 266)
  apply le_trans _ b
  exact add_le_add (mul_le_of_le_one_left (hpow 266) (by norm_num)) le_rfl

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.bare_amena_charge
