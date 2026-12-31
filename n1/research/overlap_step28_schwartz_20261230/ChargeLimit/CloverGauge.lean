import ChargeLimit.CloverLoop

/-! Gauge covariance of the clover on the actual finite torus.
The basepoint is the same for all four loops. -/
noncomputable section
open Paper Matrix MeasureTheory
namespace ChargeLimit.Clover
variable {N : ℕ+} {x y : Lattice N} {U : GaugeField N} {i j : Fin 4} {s t : Bool}
open ChargeLimit.Finite

lemma link_gauge (g : Lattice N → SU2) (U : GaugeField N) (x : Lattice N)
    (i : Fin 4) (s : Bool) :
    link (gaugeTransform g U) x i s =
      g x * link U x i s * (g (x+step i s))⁻¹ := by
  cases s
  · rfl
  simp only [link,if_true,gaugeTransform,sub_add_cancel,_root_.mul_inv_rev,inv_inv,step]
  rw [sub_eq_add_neg,mul_assoc]

theorem loop_gauge (g : Lattice N → SU2) (U : GaugeField N) (x : Lattice N)
    (i j : Fin 4) (s t : Bool) :
    loop (gaugeTransform g U) x i j s t = g x * loop U x i j s t * (g x)⁻¹ := by
  simp only [loop,link_gauge,add_right_comm x (step j t) (step i s)]
  group

lemma adjoint_inverse (g : SU2) (a b : Fin 3) :
    adjoint g⁻¹ b a = adjoint g a b := by
  have hl := mem_unitaryGroup_iff'.mp (adjoint_unitary g)
  have hr : adjoint g * adjoint g⁻¹ = 1 := by rw [← adjoint_mul,mul_inv_cancel,adjoint_one]
  have he : star (adjoint g) = adjoint g⁻¹ := by
    rw [← mul_one (star (adjoint g)),← hr,← mul_assoc,hl,one_mul]
  rw [← he,star_apply,adjoint_real]

theorem color_gauge (g h : SU2) (a : Fin 3) :
    color (g*h*g⁻¹) a = ∑ b, adjoint g a b * color h b := by
  have he : star g.val * pauli a * g.val = ∑ b, adjoint g a b • pauli b := by
    simp_rw [← adjoint_inverse g a]
    rw [adjoint_spec]
    change _ = star g.val * pauli a * star (star g.val)
    rw [star_star]
  change trace (pauli a * (g.val * h.val * star g.val)) / (2*Complex.I) = _
  rw [trace_mul_cycle',← mul_assoc,← mul_assoc,he,Finset.sum_mul,trace_sum,Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by
    rw [smul_mul_assoc,trace_smul,smul_eq_mul,color,mul_div_assoc]

theorem curvature_gauge (g : Lattice N → SU2) (U : GaugeField N) (x : Lattice N)
    (i j : Fin 4) (a : Fin 3) :
    curvature (gaugeTransform g U) x i j a =
      ∑ b, adjoint (g x) a b * curvature U x i j b := by
  simp only [curvature,loop_gauge,color_gauge,Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2
    ext s
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end ChargeLimit.Clover
