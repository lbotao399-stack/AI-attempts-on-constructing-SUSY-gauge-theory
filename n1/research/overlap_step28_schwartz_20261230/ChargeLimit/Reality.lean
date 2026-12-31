import ChargeLimit.VacuumFunctional
import ChargeLimit.Reference

/-! The complex diagonal response is real. Exchange the two smearings
in a centrally symmetric finite grid, and use locality on its outer
collar. No reflection-positivity input is needed beyond the Hilbert
inner product and the field adjoints. -/
noncomputable section
open Paper Filter
open scoped InnerProductSpace
namespace ChargeLimit.Physical.Cells
open Grid Paired
variable {T : QuantumTheory} (V : Kinematics T) (P : Paired T)

lemma anti_symm (A B : Op T) : anti V A B = anti V B A := by
  rw [anti_eq,anti_eq,add_comm]

lemma anti_vanish {A B : Op T} (h : Swap true true A B) : anti V A B = 0 := by
  change A * B = (-1:ℂ) • (B * A) at h
  change expectation V (A * B - (-1:ℂ) • (B*A)) = _
  rw [h,sub_self,map_zero]

def pairing (f g : Test) : ℂ := anti V (P.left g) (P.right f)

lemma pairing_inner (f g : Test) : pairing V P f g =
    ⟪(P.left f (vacuum V):T.H),(P.left g (vacuum V):T.H)⟫_ℂ +
    ⟪(P.right g (vacuum V):T.H),(P.right f (vacuum V):T.H)⟫_ℂ := by
  rw [pairing,anti_eq,map_add,(P.adj f).symm _ _,P.adj g _ _]
  rfl

lemma pairing_swap (f g : Test) : star (pairing V P f g) = pairing V P g f := by
  rw [pairing_inner,pairing_inner,star_add]
  simp only [Complex.star_def,inner_conj_symm]

lemma pairing_shift (a : Spatial) (f g : Test) :
    pairing V P (tr a f) (tr a g) = pairing V P f g := by
  have he : move V a (vacuum V) = vacuum V := fixed V _ _
  have hl (k : Test) := P.odd.translate V a k (vacuum V)
  have hr (k : Test) := P.oddStar.translate V a k (vacuum V)
  simp only [he] at hl hr
  rw [pairing_inner,pairing_inner]
  unfold tr
  rw [← hl,← hl,← hr,← hr]
  change ⟪(shifts V).U a (P.left f (vacuum V)),(shifts V).U a (P.left g (vacuum V))⟫_ℂ +
    ⟪(shifts V).U a (P.right g (vacuum V)),(shifts V).U a (P.right f (vacuum V))⟫_ℂ = _
  rw [LinearIsometryEquiv.inner_map_map,LinearIsometryEquiv.inner_map_map]

lemma pairing_sum {ι : Type} (s : Finset ι) (f : Test) (g : ι → Test) :
    pairing V P f (∑ i ∈ s, g i) = ∑ i ∈ s, pairing V P f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty,pairing,anti_symm,P.odd.at_zero V,map_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,← ih]
    simp only [pairing,anti_symm V _ (P.right f),P.odd.add_test V,map_add]

lemma pairing_patch (N : ℕ) (h : Profile) :
    star (pairing V P (tile h) (patch h N 0)) = pairing V P (tile h) (patch h N 0) := by
  simp only [patch,sub_zero,pairing_sum,star_sum]
  apply Finset.sum_bij' (fun i _ => flip N i) (fun i _ => flip N i)
    (fun _ hi => flip_mem hi) (fun _ hi => flip_mem hi)
    (fun _ hi => flip_twice hi) (fun _ hi => flip_twice hi)
  intro i hi
  rw [pairing_swap,center_flip hi,← pairing_shift V P (center N i) (tile h),tr_inv]

lemma reference_collar : Outside 11 2 (patch standard 12 0 - standard 11) := by
  apply outside_of_bounds
  · intro x hx
    have hu : ‖space x+0‖ ≤ ((12:ℕ):ℝ)-1 := by
      rw [add_zero]
      norm_num
      exact hx.le
    rw [sub_apply,patch_eq,θ_sum _ _ hu,mul_one,standard_time,standard_inner le_rfl hx,sub_self]
  · intro x hx
    simp [patch_eq,standard_time,τ_zero hx,standard_eq]

theorem reference_real :
    star (pairing V P (tile standard) (standard 11)) =
      pairing V P (tile standard) (standard 11) := by
  have h := anti_vanish V
    (P.odd.annulus P.oddStar V reference_collar standard_support (by norm_num))
  rw [P.odd.sub V,map_sub,sub_eq_zero] at h
  have he : pairing V P (tile standard) (patch standard 12 0) =
      pairing V P (tile standard) (standard 11) :=
    (anti_symm V _ _).trans (h.trans (anti_symm V _ _))
  rw [← he]
  exact pairing_patch V P 12 standard

end ChargeLimit.Physical.Cells
