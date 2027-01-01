import ChargeLimit.AnnSecond
import ChargeLimit.AnnPolarize

/-! The four-dimensional angular constants from the trace and polarization identities. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Annulus

variable {i j : Fin 4} {R : ℝ} {x : Space}

lemma fourth (R : ℝ) (i : Fin 4) :
    (∫ x in region R, coord 4 i x) = (∫ x in region R, radial x) / 8 := by
  have hh (j : Fin 4) : (∫ x in region R, mixed i j x) =
      (∫ x in region R, coord 4 i x) / 3 +
      (if j = i then 2 * (∫ x in region R, coord 4 i x) / 3 else 0) := by
    by_cases h : j = i
    · rw [h,if_pos rfl,diagonal]
      ring
    rw [cross R (Ne.symm h),if_neg h,add_zero]
  have he := contraction R i
  simp only [hh,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true,seconds] at he
  push_cast at he
  linarith

lemma fourth_mixed (R : ℝ) (e : i ≠ j) :
    (∫ x in region R, mixed i j x) = (∫ x in region R, radial x) / 24 := by
  rw [cross R e,fourth]
  ring

def lead (i j : Fin 4) (x : Space) :=
  16 * coord 4 i x - 16 * mixed i j x + 4 * coord 2 j x - 12 * coord 2 i x

lemma lead_int (R : ℝ) (i j : Fin 4) : IntegrableOn (lead i j) (region R) :=
  ((((coord_int R i 4).const_mul 16).sub ((mixed_int R i j).const_mul 16)).add
    ((coord_int R j 2).const_mul 4)).sub ((coord_int R i 2).const_mul 12)

theorem angular (hr : 1 ≤ R) (e : i ≠ j) :
    ∫ x in region R, lead i j x = -(4 * Real.pi^2/3) * Real.log R := by
  have hi := (coord_int R i 4).const_mul 16
  have hj := (mixed_int R i j).const_mul 16
  have hk := (coord_int R j 2).const_mul 4
  have hl := (coord_int R i 2).const_mul 12
  have h₁ : IntegrableOn (fun x => 16 * coord 4 i x - 16 * mixed i j x) (region R) := hi.sub hj
  have h₂ : IntegrableOn (fun x => 16 * coord 4 i x - 16 * mixed i j x + 4 * coord 2 j x)
      (region R) := h₁.add hk
  unfold lead
  rw [integral_sub h₂ hl,integral_add h₁ hk,integral_sub hi hj]
  simp only [integral_const_mul,fourth,fourth_mixed R e,seconds,radial_log hr]
  ring

end ChargeLimit.Annulus
