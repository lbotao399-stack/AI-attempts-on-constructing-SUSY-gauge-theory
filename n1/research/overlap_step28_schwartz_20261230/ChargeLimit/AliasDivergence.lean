import ChargeLimit.AliasFlux
import ChargeLimit.AliasLaplacian

/-! No longitudinal term remains in the bilinear Wilson form against an arbitrary test. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.AxialSchur

open Whitney (Sites Scalar Edges Bit root node lo hi hi_ne lo_ne hi_self lo_self
  mass dot diff back lap curl wilson down energy schur)
variable {N : ℕ+} {i j k l d : Fin 4} {x y : Sites N} {b : Bit}
variable {f g : Scalar N} {t s u r : ℝ}
variable {A B : Edges N} {V : Edges (N*2)}

lemma no_div (h : ∀ x, f (x+unitStep i) = f x) (a : Fin 4) (g : Scalar N) :
    dot (diff a f) (diff i g) = 0 := by
  rw [Whitney.dot_flip,← Whitney.duality,shift_zero h]
  simp [dot]

theorem divergence (h : ∀ x, f (x+unitStep i) = f x) (A : Edges N) :
    wilson (edge i f) A = 2 * dot (A i) (lap f) := by
  rw [flux_pair,edge_flux,Whitney.lap_pair]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [Whitney.dot_flip (diff a (A i))]
  have hv := no_div h a (A a)
  rw [show dot (diff a f) (curl A a i) =
      dot (diff a f) (diff a (A i)) - dot (diff a f) (diff i (A a)) from ?_,hv,sub_zero]
  simp only [dot,← Finset.sum_sub_distrib,curl,Pi.sub_apply,mul_sub]

lemma eigen (h : Wave j t f) : lap f = t • f := by
  funext x
  rw [full,Finset.sum_eq_single j]
  · rw [stencil,Pi.smul_apply,smul_eq_mul]
    linarith only [h.equation x]
  · intro d _ hd
    rw [stencil,h.fixed d hd,h.reverse hd]
    ring
  · simp

lemma coarse (h : Wave j t f) (he : i ≠ j) (A : Edges N) :
    wilson (edge i f) A = 2 * t * dot (A i) f := by
  rw [divergence (h.fixed i he),eigen h,dot,dot]
  simp only [Finset.mul_sum,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun x _ => by ring

end ChargeLimit.AxialSchur
