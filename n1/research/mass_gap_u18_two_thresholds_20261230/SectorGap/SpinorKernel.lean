import SectorGap.RealCharges

/-!
# Zero vectors of a real spinor charge

On the invariant core the square commutes with every real charge.
Thus every real charge preserves the smooth kernel. An infinitesimal
change of spin frame can then detect an additional zero direction
using continuity of the vectors alone.
-/

noncomputable section
open Filter XuGap
open scoped InnerProductSpace ComplexConjugate Topology

namespace SectorGap.Charges

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} (G : Superalgebra D)

def direction (z : Fin 2 → ℂ) : Module.End ℂ D :=
  axis G 0 (z 0) + axis G 1 (z 1)

theorem axis_sym (i : Fin 2) (z : ℂ) (x y : D) :
    ⟪axis G i z x,y⟫_ℂ = ⟪x,axis G i z y⟫_ℂ :=
  symmetric G i z x y

theorem direction_sym (z : Fin 2 → ℂ) (x y : D) :
    ⟪direction G z x,y⟫_ℂ = ⟪x,direction G z y⟫_ℂ := by
  simp only [direction,LinearMap.add_apply,inner_add_left,inner_add_right,axis_sym]

private theorem spin_comm (i j : Fin 2) (z : Fin 2 → ℂ) :
    Commute (bispinor G.P i j) (direction G z) := by
  have a (μ : Fin 4) (k : Fin 2) : Commute (G.P μ) (axis G k (z k)) :=
    ((G.commQ μ k).smul_right _).add_right ((G.commBar μ k).smul_right _)
  have b (μ : Fin 4) : Commute (G.P μ) (direction G z) := (a μ 0).add_right (a μ 1)
  unfold bispinor
  split_ifs
  · exact (b 0).add_left (b 3)
  · exact (b 0).sub_left (b 3)
  · exact (b 1).sub_left ((b 2).smul_left _)
  · exact (b 1).add_left ((b 2).smul_left _)

theorem square_comm (z : Fin 2 → ℂ) (j : Fin 2) (w : ℂ) :
    Commute (direction G z * direction G z) (axis G j w) := by
  have one (i : Fin 2) : Commute (anti (axis G i (z i)) (axis G j w)) (direction G z) := by
    rw [algebra]
    exact ((spin_comm G i j z).smul_left _).add_left ((spin_comm G j i z).smul_left _)
  have e : anti (direction G z) (axis G j w) = anti (axis G 0 (z 0)) (axis G j w) +
      anti (axis G 1 (z 1)) (axis G j w) := by
    simp only [direction,anti,add_mul,mul_add]
    abel
  have k := ((one 0).add_left (one 1)).eq
  rw [← e] at k
  simp only [anti,add_mul,mul_add,mul_assoc] at k
  rw [add_comm] at k
  exact (mul_assoc _ _ _).trans (add_right_cancel k.symm)

theorem invariant_kernel {z : Fin 2 → ℂ} {v : D} (hv : direction G z v = 0)
    (j : Fin 2) (w : ℂ) : direction G z (axis G j w v) = 0 := by
  have e := DFunLike.congr_fun (square_comm G z j w).eq v
  simp only [Module.End.mul_apply,hv,map_zero] at e
  apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
  rw [direction_sym,e,inner_zero_right]

/-- If along a strongly continuous turn the original charge becomes a
nonzero multiple of the j-th charge, that charge already killed v.
The coefficient may tend to zero. No graph continuity is needed. -/
theorem kernel_turn {z : Fin 2 → ℂ} {v : D} (hv : direction G z v = 0)
    (j : Fin 2) (w : ℂ) (u : ℝ → D)
    (lim : Tendsto (fun t => (u t : H)) (𝓝[>] (0 : ℝ)) (𝓝 (v : H)))
    (turn : ∀ t : ℝ, 0 < t → direction G z (u t) = (t : ℂ) • axis G j w (u t)) :
    axis G j w v = 0 := by
  have a (t : ℝ) (ht : 0 < t) :
      ⟪axis G j w (axis G j w v),u t⟫_ℂ = 0 := by
    have p := direction_sym G z (axis G j w v) (u t)
    rw [invariant_kernel G hv,inner_zero_left,turn t ht,inner_smul_right] at p
    rw [axis_sym]
    exact (mul_eq_zero.mp p.symm).resolve_left (by exact_mod_cast ht.ne')
  have b : ⟪axis G j w (axis G j w v),v⟫_ℂ = 0 := by
    apply tendsto_nhds_unique ((tendsto_const_nhds
      (x := (axis G j w (axis G j w v) : H))).inner lim)
    exact tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun t ht =>
      (a t ht).symm)
  rw [axis_sym,inner_self_eq_zero] at b
  exact b

theorem axis_zero {i : Fin 2} {w : ℂ} (hw : w ≠ 0) {v : D}
    (h : axis G i w v = 0) : G.Q i v = 0 ∧ G.bar i v = 0 := by
  have k := DFunLike.congr_fun (algebra G i i w w) v
  simp only [anti,LinearMap.add_apply,Module.End.mul_apply,h,map_zero,
    LinearMap.smul_apply,zero_add] at k
  rw [← two_smul ℂ,smul_smul] at k
  have e : bispinor G.P i i v = 0 :=
    (smul_eq_zero.mp k.symm).resolve_left (by simp [hw])
  have d := G.diagonal i v
  rw [G.mixed,LinearMap.smul_apply,e,smul_zero,inner_zero_right,Complex.zero_re] at d
  constructor <;> apply norm_eq_zero.mp <;> nlinarith [sq_nonneg ‖G.Q i v‖,sq_nonneg ‖G.bar i v‖]

end SectorGap.Charges

#print axioms SectorGap.Charges.square_comm
#print axioms SectorGap.Charges.invariant_kernel
#print axioms SectorGap.Charges.kernel_turn
#print axioms SectorGap.Charges.axis_zero
