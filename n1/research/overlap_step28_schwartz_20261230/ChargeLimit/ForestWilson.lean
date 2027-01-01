import ChargeLimit.ForestTotal
import ChargeLimit.TreeAction

/-! The nonlinear estimate in the paper's exact SU(2) normalization. -/
noncomputable section
open Paper
namespace ChargeLimit.Forest
open Whitney (Bit root node lo hi lo_self hi_self lo_ne hi_ne)
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {b d : Bit}

open scoped Matrix.Norms.L2Operator Topology
open Force (chord)
variable {U V : GaugeField (N*2)} {t : Paper.Lattice (N*2) → SU2}

theorem su : Length chord :=
  ⟨Force.chord_nonneg,by simp [Force.chord],size_inv,size_mul,size_conj⟩

lemma loop_swap (U : GaugeField N) (y : Lattice N) (i j : Fin 4) :
    loop U y j i = (loop U y i j)⁻¹ := by
  unfold loop
  group

lemma ordered_energy (U : GaugeField N) (y : Lattice N) :
    ∑ i, ∑ j, chord (loop U y i j) ^ 2 =
      4 * ∑ i, ∑ j, if i < j then Force.energy (plaquette U y i j) else 0 := by
  have hl (i j : Fin 4) :
      2 * Force.energy (plaquette U y i j) = chord (loop U y i j) ^ 2 :=
    Force.energy_eq _
  rw [show (4:ℝ) = 2 * 2 by norm_num,mul_assoc,two_mul]
  conv_rhs =>
    rhs
    arg 2
    rw [Finset.sum_comm]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h|h|h
  · rw [if_pos h,if_neg (not_lt_of_ge h.le),mul_zero,add_zero,hl]
  · subst j
    simp [loop,su.unit]
  rw [if_neg (not_lt_of_ge h.le),if_pos h,mul_zero,zero_add,hl,loop_swap U y i j,su.inv]

theorem actual (U : GaugeField (N*2)) : curvatureSq chord U = Tree.wilson U := by
  rw [curvatureSq,Tree.wilson,Force.action,Force.faces,Finset.sum_filter,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,Force.loop,Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [ordered_energy]
  simp only [Finset.mul_sum]

theorem fixed_wilson (h : Fixed U) :
    distanceSq chord U ≤ 32 * Tree.wilson U := by
  rw [← actual]
  exact su.global_bound h

theorem gauge_wilson (U : GaugeField (N*2)) (t : Paper.Lattice (N*2) → SU2) :
    Tree.wilson (gaugeTransform t U) = Tree.wilson U := by
  change Tree.wilson (gauge t U) = _
  simp only [← actual,curvatureSq,su.invariant]

theorem reduce_wilson (U : GaugeField (N*2)) :
    Tree.wilson (reduce U) = Tree.wilson U :=
  gauge_wilson U (lift U)

end ChargeLimit.Forest
