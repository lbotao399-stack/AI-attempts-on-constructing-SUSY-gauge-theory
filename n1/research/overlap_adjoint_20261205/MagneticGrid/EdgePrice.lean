import PermutationPrice

/-!
# The actual gauge coordinates with fixed seams and variable perturbation
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Set Matrix
open scoped Matrix.L2OpNorm
open XuGap.NativePTransitions947 XuGap.NativePSU2947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.ActualFiniteSU2OverlapU01 (Site Config SU2 coord advance fundamental colorBasis)
open XuGap.ActualU1AdjointAlgebraU01
open XuGap.MagneticSpin947 (Spin)

variable {n : ℕ} [NeZero n]

theorem cayley_shift (i : Fin 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Icc (0:Vec) 1, ∀ t ∈ Icc (0:ℝ) 1,
      ‖cayleyMat (chargeEntry 1 t x i) - 1‖ ≤ C*t := by
  let F (p : Vec × ℝ) := cayleyMat (chargeEntry 1 p.2 p.1 i)
  have h : ContDiff ℝ 1 F := (smooth_cayley.comp (smooth_charge 1 i)).of_le (by norm_num)
  let s := Icc (0:Vec) 1 ×ˢ Icc (0:ℝ) 1
  have k : IsCompact s := isCompact_Icc.prod isCompact_Icc
  have c : Convex ℝ s := (convex_Icc _ _).prod (convex_Icc _ _)
  obtain ⟨C,e⟩ := k.exists_bound_of_continuousOn (h.continuous_fderiv le_rfl).continuousOn
  refine ⟨|C|+1,by positivity,?_⟩
  intro x hx t ht
  have a := c.norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => (h.differentiable le_rfl) y)
    (fun y hy => (e y hy).trans (by linarith [le_abs_self C] : C ≤ |C|+1))
    (show (x,(0:ℝ)) ∈ s from ⟨hx,left_mem_Icc.mpr zero_le_one⟩)
    (show (x,t) ∈ s from ⟨hx,ht⟩)
  have b : ‖(x,t) - (x,(0:ℝ))‖ = t := by
    simp [Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg ht.1,ht.1]
  have d : F (x,0)=1 := by
    rw [show F (x,0) = cayleyMat 0 by simp [F,chargeEntry]]
    exact congrArg Units.val cayley_zero
  rw [d,b] at a
  exact a

theorem edge_chord (x : Vec) (i : Fin 4) (ε t : ℝ) :
    ‖(edge ε t x i:Mat) - (edge 0 t x i:Mat)‖ ≤
      ‖cayleyMat (chargeEntry 1 (ε*t) x i) - 1‖ := by
  have a : chargeEntry ε t x i = chargeEntry 1 (ε*t) x i := by
    simp only [chargeEntry,mul_one,mul_comm t ε]
  have b : chargeEntry 0 t x i = 0 := by simp [chargeEntry]
  rw [edge,edge,a,b,cayley_zero,Units.val_mul,Units.val_mul,←sub_mul]
  exact (norm_mul_le _ _).trans_eq (by rw [special_norm _ (diagonalU_SU _),mul_one]; rfl)

theorem physical_chord (ε : ℝ) (x : Site n) (i : Fin 4) :
    ‖fundamental (seam (reference 0 n) (x,i)) - fundamental (seam (reference ε n) (x,i))‖ ≤
      ‖cayleyMat (chargeEntry 1 (ε*(n:ℝ)⁻¹) (vertex x) i) - 1‖ := by
  rw [norm_sub_rev]
  change ‖(unitaryLink (seam (reference ε n) (x,i)):Mat) -
    (unitaryLink (seam (reference 0 n) (x,i)):Mat)‖ ≤ _
  rw [forward_link,forward_link,Units.val_mul,Units.val_mul,←sub_mul]
  refine (norm_mul_le _ _).trans ?_
  rw [special_norm _ (show SU (rotation _ _) from Omega_SU _ _),mul_one]
  exact edge_chord _ _ _ _

def linkPrice (C : ℝ) : Prop :=
  ∀ (n : ℕ) [NeZero n], ∀ ε ∈ Icc (0:ℝ) 1,
    nearby (seam (reference 0 n)) (seam (reference ε n)) (C*(ε*(n:ℝ)⁻¹))

theorem uniform_link_price : ∃ C : ℝ, 0 < C ∧ linkPrice C := by
  choose C c h using cayley_shift
  obtain ⟨D,d⟩ := (Set.finite_range C).bddAbove
  refine ⟨D,(c 0).trans_le (d (mem_range_self 0)),?_⟩
  intro n _ ε he x i
  have a : ε*(n:ℝ)⁻¹ ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg he.1 (mesh_range n).1, mul_le_one₀ he.2 (mesh_range n).1 (mesh_range n).2⟩
  exact (physical_chord ε x i).trans ((h i _ (vertex_range x) _ a).trans
    (mul_le_mul_of_nonneg_right (d (mem_range_self i)) a.1))

omit [NeZero n] in
theorem seam_chord (U V : Config n) {r : ℝ} (h : U ∈ patch V r) :
    nearby (seam U) (seam V) r := by
  intro x i
  have b := ((patch_mem U V r).mp h (x,i)).le
  rw [seam,seam,ActualU1GaugeAdmissionU01.fund_mul,ActualU1GaugeAdmissionU01.fund_mul,←sub_mul]
  exact (norm_mul_le _ _).trans (by rw [link_norm,mul_one]; exact b)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.cayley_shift
#print axioms XuGap.MagneticGrid.edge_chord
#print axioms XuGap.MagneticGrid.physical_chord
#print axioms XuGap.MagneticGrid.uniform_link_price
#print axioms XuGap.MagneticGrid.seam_chord
