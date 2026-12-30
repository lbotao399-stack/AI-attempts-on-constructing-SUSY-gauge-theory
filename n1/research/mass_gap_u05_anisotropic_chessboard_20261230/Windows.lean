import StripBound.SpatialMove
import StripBound.Piecewise
import StripBound.Timing

/-! The normalized pieces can be recentered in space while preserving the time interval. -/
noncomputable section
namespace StripBound
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag LatticeDag.BoundsSplit
open scoped ComplexConjugate
open LatticeDag.FieldNodes
variable {o : Ops} {G : Points} {S : Schwinger}
variable {u v w z : Word} {p q : Mark} {f g : Test} {U V W : Label}
variable {a b t s δ ℓ ε : ℝ} {x y : E4} {j k m n : ℕ}
variable {θ : Fin 4 → Label → Label}
variable {F K : Packet}
variable {l l' : Word} {N M r : ℕ} {A : Finset Label} {h B X R κ : ℝ}
variable {tr : Trajectory} {D : Notes tr} {P : Budget D A}
variable {χ : Renormalization tr} {z₀ : MassLift.Scalar} {σ : Selection χ}
open MassLift
variable {idx : Fin 4 → ℤ}
def undo (v : E4) := axis 0 (v 0) - v

theorem undo_spatial (v : E4) : undo v 0 = 0 := by
  simp only [undo,PiLp.sub_apply,component,ite_true,sub_self]

theorem Near.move_test (a : Near ε f) (e : y 0 = 0) : Near ε (shiftT y f) := by
  refine ⟨a.pos,compact_shift a.compact _,fun x hx => ?_⟩
  simpa only [PiLp.sub_apply,e,sub_zero] using a.time _ (shiftT_supp hx)

theorem local_cut (h : 0 < D.a₀) (a : Near ε f) (b : 2+4*D.a₀ ≤ R)
    (z : V ∈ A) (v : E4) (r : ℕ) :
    Small A R r ε (V,shiftT (undo v) (normalizedTest r (V,cut h v f))) := by
  let p : Mark := (V,cut h v f)
  let j := undo v
  have c := (a.shrink ((normalized_sub r p).trans (cut_sub h v f))).move_test (undo_spatial v)
  refine ⟨z,c.compact,?_,?_,?_⟩
  · intro q hq x hx
    have e := List.mem_singleton.mp hq
    subst q
    exact abs_le.mp (c.time x hx)
  · intro μ hμ q hq x hx
    have e := List.mem_singleton.mp hq
    subst q
    have t := cut_closed h v f (normalized_sub r p (shiftT_supp hx))
    rw [Metric.mem_closedBall,dist_eq_norm] at t
    have k := (PiLp.norm_apply_le _ μ).trans t
    simp only [Real.norm_eq_abs,abs_le,PiLp.sub_apply,undo,component,if_neg (space_mem.mp hμ)] at k
    constructor <;> linarith
  intro q hq n hn
  have e := List.mem_singleton.mp hq
  subst q
  exact (shiftT_norm j (normalizedTest r p) n).trans (normalized_unit le_rfl p _ hn)

def share (r : ℕ) (V : Label) (f : Test) := normalizedTest r (V,f)

theorem share_total (r : ℕ) (V : Label) (f : Test) :
    (gauge r f : ℂ) • share r V f = f := by
  change (gauge r f : ℂ) • ((gauge r f : ℂ)⁻¹ • f) = f
  by_cases h : gauge r f = 0
  · rw [gauge_zero r f h,smul_zero,smul_zero]
  rw [smul_smul,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr h),one_smul]

def fragment (D : Notes tr) (h : 0 < D.a₀) (M : ℕ) (f : Test) (n : Fin 4 → ℕ) :=
  cut h (gridVec D (offset M n)) f

theorem partition (h : 0 < D.a₀) (f : Test) (a : HasCompactSupport f)
    (r : ℕ) (V : Label) :
    ∃ M, f = ∑ n ∈ tiles M, (gauge r (fragment D h M f n) : ℂ) •
      share r V (fragment D h M f n) := by
  obtain ⟨d,b⟩ := a.isCompact.isBounded.subset_closedBall 0
  let M := latticeSize D.a₀ d
  refine ⟨M,?_⟩
  simp_rw [share_total]
  ext x
  rw [apply_sum]
  change f x = ∑ n ∈ tiles M, boxMask D.a₀ (x - gridVec D (offset M n)) * f x
  rw [← Finset.sum_mul]
  by_cases e : f x = 0
  · simp [e]
  have c : ‖x‖ ≤ d := by simpa using Metric.mem_closedBall.mp (b (subset_tsupport f e))
  have z (j : Fin 4) : |x j| ≤ d := by simpa using (PiLp.norm_apply_le x j).trans c
  exact ((congrArg (· * f x) (window_total D h z)).trans (one_mul _)).symm

#print axioms StripBound.undo
#print axioms StripBound.undo_spatial
#print axioms StripBound.Near.move_test
#print axioms StripBound.local_cut
#print axioms StripBound.share
#print axioms StripBound.share_total
#print axioms StripBound.fragment
#print axioms StripBound.partition

end StripBound
end
