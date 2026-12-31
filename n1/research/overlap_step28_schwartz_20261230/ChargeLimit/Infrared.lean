import ChargeLimit.Frozen
import ChargeLimit.Step28

/-! Derive the translation modulus on both chiralities simultaneously
from the compact vacuum contact. All estimates are in dimension three.
No mass gap, particle decomposition or low-momentum ansatz is used. -/
noncomputable section
open Paper Filter
open scoped InnerProductSpace
namespace ChargeLimit.Physical
namespace Cells
open Paired Grid
variable {T : QuantumTheory} (P : Paired T) (W : Kinematics T)

theorem paired_shift (ht : Tempered T) (hz : ZeroCell P W) (h : Profile) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ a : Spatial, ‖a‖ ≤ 1 →
      ‖P.Xv W (tr a (h n) - h n)‖ ≤ C / √(length n) * ‖a‖ := by
  obtain ⟨r,hr,hr'⟩ := tile_radius h
  obtain ⟨d,hd⟩ := exists_nat_ge (6*r)
  obtain ⟨L,hL,rows⟩ := patch_rows P W hz h
  obtain ⟨A,ha,active'⟩ := active h
  obtain ⟨B,hB⟩ := exists_nat_ge (A+L+1)
  obtain ⟨C,hC,hy⟩ := rem_bound P W ht h B
  obtain ⟨D,_,hdiff⟩ := coeff_bound h d B
  let M := ‖P.Xv W (tile h)‖
  let V := (2*(B:ℝ)+1)^3
  refine ⟨√(2*V*(offsets d).card*(C^2+(D*M)^2)),Real.sqrt_nonneg _,?_⟩
  intro n a ha'
  let N := B*(n+1)
  let y (i : Index) := P.Xv W (remTest h n a (center N i))
  let z (i : Index) := P.Xv W (tr (center N i) (tile h))
  let c (i : Index) := coeff h n a (center N i)
  have hn : (N:ℝ) = B * length n := by simp [N,length]
  have hsize (x : Spatial) (hx : coeff h n a x ≠ 0) :
      ‖x‖ + L ≤ (N:ℝ)-1 := by
    rw [hn]
    have h := active' n a ha' x hx
    have hb := mul_le_mul_of_nonneg_right hB (length_pos n).le
    nlinarith [length_one n,mul_le_mul_of_nonneg_left (length_one n) hL]
  have hcenter (i : Index) (hi : i ∈ box N) :
      ‖σ n • center N i‖ ≤ (B:ℝ) := by
    rw [σ_norm,σ,← div_eq_inv_mul,div_le_iff₀ (length_pos n),← hn]
    exact center_le hi
  have hsep (i j : Index) (hij : ¬ Near d N i j) :
      6*r ≤ ‖center N i-center N j‖ := hd.trans (lt_of_not_ge hij).le
  have hy' (i : Index) :
      Within (center N i) r (remTest h n a (center N i)) :=
    Within.move (fun x hx => hr' x (err_support _ _ _ _ hx)) _
  have hz' (i : Index) : Within (center N i) r (tr (center N i) (tile h)) := hr'.move _
  apply Gram.cube_bound (s:=box N) (N:=Near d N) (Y:=y) (Z:=z) (c:=c) (D:=(offsets d).card)
    (A:=V) (B:=C) (C:=D) (M:=M) (length_pos n)
    (by unfold V; positivity) hC (norm_nonneg _) (norm_nonneg _)
    (neighbours d N) (box_cost B n)
  · exact fun i _ j _ hij =>
      P.local_orthogonal W (by linarith) (hsep i j hij) (hy' i) (hy' j)
  · exact fun i _ j _ hij =>
      P.local_orthogonal W (by linarith) (hsep i j hij) (hz' i) (hz' j)
  · exact fun i _ hi => rows N (center N i) (hsize _ hi)
  · exact fun i hi => hy n a ha' _ (hcenter i hi)
  · exact fun i _ => (P.shift_norm W _ _).le
  · exact fun i _ j hj hij => hdiff n a ha' _ _ (hcenter j hj) hij
  · rw [split_sum h (N:=N) (n:=n) (a:=a) (fun x hx => by linarith [hsize x hx]),map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_add,map_smul]

theorem both_bounds (ht : Tempered T) (hz : ZeroCell P W) (h : Profile) :
    VacuumBound (shifts W) (fun n => (P.left (h n) (vacuum W):T.H)) ∧
    VacuumBound (shifts W) (fun n => (P.right (h n) (vacuum W):T.H)) := by
  obtain ⟨C,hC,hb⟩ := paired_shift P W ht hz h
  exact ⟨⟨C,hC,fun n => (shifts W).modulus_of_unit fun a ha =>
    (P.components W a (h n)).1.trans (hb n a ha)⟩,
    ⟨C,hC,fun n => (shifts W).modulus_of_unit fun a ha =>
    (P.components W a (h n)).2.trans (hb n a ha)⟩⟩

end Cells
open Cells
variable {T : QuantumTheory} {z y : ℂ}

/-- Finite-radius contact version. No graph scale, charge, adjoint
charge, profile limit or spectral data are arguments. -/
theorem step28_of_zero_cell (W : SectorBase T) (D : WordCore W) (c : conserved T z y)
    (hz : ∀ α, ZeroCell (currents (kinBase W) z y α) (kinBase W)) :
    ∃! pair : Charge T × Charge T, LimitPair (kinBase W) c pair.1 pair.2 :=
  step28 W D (graphEnergy (kinBase W) W.tempered) c
    (fun α h => (both_bounds _ _ W.tempered (hz α) h).1)
    (fun α h => (both_bounds _ _ W.tempered (hz α) h).2)

theorem step28_of_zero_contact (W : SectorBase T) (D : WordCore W) (c : conserved T z y)
    (h : ∀ α, ZeroContact (currents (kinBase W) z y α) (kinBase W)) :
    ∃! pair : Charge T × Charge T, LimitPair (kinBase W) c pair.1 pair.2 :=
  step28_of_zero_cell W D c fun α => (h α).cell _ _

end ChargeLimit.Physical
