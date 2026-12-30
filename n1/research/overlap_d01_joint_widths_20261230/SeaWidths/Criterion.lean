import SeaWidths.Group

/-! The exact diagonal cost for all real profiles is the largest squared row norm at a single site and open color. No count of unoccupied labels enters. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaWidths

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry
variable {n : ℕ} [NeZero n] {ι : Type*} {I : Finset ι} {k : ι → Label n}
    {C : ℝ}

def rows (I : Finset ι) (k : ι → Label n) (p : ι → ℝ) (C : ℝ) : Prop :=
  ∀ a ∈ I.image k, (∑ i ∈ I.filter (fun i => k i = a), (p i)^2) ≤ C

theorem row_bound {p : ι → ℝ} (h : rows I k p C) (c : ι → ℝ) :
    grouped I k (fun i => c i * p i) ≤ C * ∑ i ∈ I, (c i)^2 := by
  unfold grouped
  conv_rhs => rw [← Finset.sum_fiberwise_of_maps_to
    (fun _ => Finset.mem_image_of_mem k),Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  exact (Finset.sum_mul_sq_le_sq_mul_sq _ c p).trans
    ((mul_le_mul_of_nonneg_left (h a ha) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans_eq
      (mul_comm _ C))

theorem row_necessary {p : ι → ℝ}
    (h : ∀ c : ι → ℝ, grouped I k (fun i => c i * p i) ≤ C * ∑ i ∈ I, (c i)^2) :
    rows I k p C := by
  intro a ha
  let c := fun i => if k i = a then p i else 0
  let J := I.filter fun i => k i = a
  let R := ∑ i ∈ J, (p i)^2
  have e : (∑ i ∈ J, c i * p i) = R := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [show c i = p i from if_pos (Finset.mem_filter.mp hi).2,pow_two]
  have e' : (∑ i ∈ I, c i ^2) = R := by
    simp [c,R,J,Finset.sum_filter,ite_pow]
  have lo : (∑ i ∈ J, c i * p i)^2 ≤ grouped I k (fun i => c i * p i) :=
    Finset.single_le_sum (f:=fun b => (∑ i ∈ I.filter (fun i => k i = b), c i * p i)^2)
      (fun b _ => sq_nonneg _) ha
  have hh := lo.trans (h c)
  rw [e,e',pow_two] at hh
  by_contra hn
  have h' : C < R := not_le.mp hn
  have hr : 0 ≤ R := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact (not_lt.mpr hh) (mul_lt_mul_of_pos_right h' (lt_of_le_of_ne hr (by
    intro he
    have he' := h (fun _ => 1)
    have hj : 0 < (I.card:ℝ) := by
      obtain ⟨j,hj,_⟩ := Finset.mem_image.mp ha
      exact_mod_cast Finset.card_pos.mpr ⟨j,hj⟩
    have hnn : 0 ≤ grouped I k (fun i => (1:ℝ) * p i) :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have he'' := hnn.trans he'
    simp only [one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at he''
    exact (not_lt_of_ge (nonneg_of_mul_nonneg_left he'' hj)) (h'.trans_eq he.symm))))

theorem row_iff (p : ι → ℝ) :
    (∀ c : ι → ℝ, grouped I k (fun i => c i * p i) ≤ C * ∑ i ∈ I, (c i)^2) ↔
    rows I k p C := ⟨row_necessary,row_bound⟩

#print axioms XuGap.SeaWidths.rows
#print axioms XuGap.SeaWidths.row_bound
#print axioms XuGap.SeaWidths.row_necessary
#print axioms XuGap.SeaWidths.row_iff

end XuGap.SeaWidths
