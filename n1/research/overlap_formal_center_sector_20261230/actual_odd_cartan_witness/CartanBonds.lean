import CartanFaces

/-! Exact exceptional bond count and pointwise estimates away from wraps. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {N : Side}

def wrapBonds (N : Side) := Finset.univ.filter (fun e : Edge (Site N) => e.1 e.2 = -1)

def wrapChart (N : Side) : {e : Edge (Site N) // e.1 e.2 = -1} ≃
    Axis × (Fin 3 → Per N) where
  toFun e := (e.val.2, Fin.removeNth (α:=fun _ => Per N) e.val.2 e.val.1)
  invFun p := ⟨(Fin.insertNth (α:=fun _ => Per N) p.1 (-1) p.2,p.1),Fin.insertNth_apply_same (α:=fun _ => Per N) p.1 (-1) p.2⟩
  left_inv := by
    rintro ⟨⟨x,i⟩,h⟩
    apply Subtype.ext
    change (Fin.insertNth (α:=fun _ => Per N) i (-1) (Fin.removeNth i x),i) = (x,i)
    exact Prod.ext (Fin.insertNth_eq_iff.mpr ⟨h.symm,rfl⟩) rfl
  right_inv := by
    rintro ⟨i,f⟩
    exact Prod.ext rfl (Fin.removeNth_insertNth (α:=fun _ => Per N) i (-1) f)

theorem wrap_count (N : Side) : (wrapBonds N).card = 4 * N.val^3 := by
  rw [wrapBonds,← Fintype.card_subtype, Fintype.card_congr (wrapChart N),
    Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,ZMod.card]

theorem magnetic_bond (l : Label) (α : Axis → ℝ) (e : Edge (Site N)) (h : e ∉ wrapBonds N) :
    ‖1 - fund (magnetic N l α e)‖ ≤ 3 * Real.pi / N.val + |α e.2| / (2*N.val) := by
  have pos := nPos N
  have he : e.1 e.2 ≠ -1 := by simpa [wrapBonds] using h
  let f := fun k => (upperM l k e.2 : ℝ) * (e.1 k).val
  have total : |∑ k, f k| ≤ 3 * (N.val:ℝ) := by
    have eq : f e.2 = 0 := by simp [f,upperM_zero _ _ _ le_rfl]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ e.2), eq, add_zero]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have q : ∀ k ∈ Finset.univ.erase e.2, |f k| ≤ (N.val:ℝ) := by
      intro k _
      unfold f
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (e.1 k).val : (0:ℝ) ≤ ((e.1 k).val:ℝ))]
      exact (mul_le_of_le_one_left (Nat.cast_nonneg _) (upperM_bound _ _ _)).trans
        (Nat.cast_le.mpr (ZMod.val_lt _).le)
    apply (Finset.sum_le_card_nsmul _ _ _ q).trans
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin,
        nsmul_eq_mul]
    norm_num
  apply (zrot_chord _).trans
  have eq : angle l α e = strength N * (∑ k, f k) + α e.2 / (2*N.val) := by
    simp [angle,strand,wrapX,he,f]
  rw [eq]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos (strength_pos _),abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)*N.val)]
  apply add_le_add_left
  exact (mul_le_mul_of_nonneg_left total (strength_pos _).le).trans_eq (by
    unfold strength
    field_simp)

#print axioms wrap_count
#print axioms magnetic_bond
end Actual1655.EvenFlux
