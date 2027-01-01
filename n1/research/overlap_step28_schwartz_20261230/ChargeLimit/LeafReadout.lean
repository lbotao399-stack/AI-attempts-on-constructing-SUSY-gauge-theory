import ChargeLimit.LeafGain
import ChargeLimit.TreeWeighted

/-! Read the quarter and the second-difference error on the literal fine and coarse group curves. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tree
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {a b : Fin 3}

open Whitney (Sites Edges Faces curl down diff)
variable {U V : ℝ → GaugeField N} {A B : Links N} {u : ℝ → GaugeField (N*2)} {D : Links (N*2)}

open Whitney (lapFaces centered readClover)

theorem Tangent.reference (k : Tangent U A) (x : Sites N) (i j : Fin 4) (a : Fin 3) :
    HasDerivAt (fun t => (-2:ℂ)*Clover.curvature (U t) x i j a)
      (centered (curl (A a)) i j x : ℂ) 0 := by
  have he := (HasDerivAt.fun_sum (u:=Finset.univ) fun s _ =>
    HasDerivAt.fun_sum (u:=Finset.univ) fun r _ =>
      k.oriented x i j s r a).const_mul (1/4:ℂ)
  apply (he.const_mul (-2:ℂ)).congr_deriv
  simp only [centered,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_ofNat,Complex.ofReal_sum,← Finset.mul_sum]
  ring

def discrepancy (u : ℝ → GaugeField (N*2)) (U : ℝ → GaugeField N)
    (a : Fin 3) (i j : Fin 4) (x : Sites N) : ℝ :=
  ‖_root_.deriv (fun t => 4 * Adapter.physical (u t) x i j a -
    (-2:ℂ) * Clover.curvature (U t) x i j a) 0‖

theorem identify (h : Tangent u D) (k : Tangent U A) (hd : Aligned D A)
    (a : Fin 3) (i j : Fin 4) :
    Whitney.size (discrepancy u U a i j) =
      Whitney.size (readClover (A a) i j - centered (curl (A a)) i j) := by
  have hd' (x : Sites N) := (((h.physical x i j a).const_mul 4).sub (k.reference x i j a)).deriv
  simp only [Pi.sub_def] at hd'
  simp only [Whitney.size,Whitney.mass,discrepancy,hd',readClover,hd a,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul]
  simp only [← Complex.ofReal_ofNat,← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,sq_abs]

theorem quarter (h : Tangent u D) (k : Tangent U A) (hd : Aligned D A)
    (a : Fin 3) (i j : Fin 4) :
    Whitney.size (discrepancy u U a i j) ≤ 2048 * Whitney.total (lapFaces (curl (A a))) := by
  rw [identify h k hd]
  exact Whitney.gain _ _ _

end ChargeLimit.Tree
