import ChargeLimit.AliasDivergence
import ChargeLimit.AliasLive

/-! The exact Schur multiplier against every test, and optimality in the entire constrained fiber. -/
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

lemma feasible (F : Frame i j k l) (h : Wave j t f) :
    down (edge i (trial j k l t f)) = edge i f := by
  funext d x
  rw [Whitney.down_formula]
  by_cases he : d = i
  · subst d
    simp only [edge,if_true,constant F h,halves h]
    ring
  simp [edge,he]

theorem fine (F : Frame i j k l) (h : Wave j t f) (V : Edges (N*2)) :
    wilson (edge i (trial j k l t f)) V = ratio t * wilson (edge i f) (down V) := by
  rw [divergence (constant F h),source_dot F h,coarse h F.ij]
  ring

theorem multiplier (e : i ≠ j) (h : Wave j t f) (B : Edges N) :
    Whitney.induced (edge i f) B = ratio t * wilson (edge i f) B := by
  obtain ⟨k,l,F⟩ := complete e
  obtain ⟨V,hv,he⟩ := Whitney.attained B
  have hn := Whitney.normal B (Whitney.difference (feasible F h))
  rw [Whitney.symmetry,Whitney.sub_left,sub_eq_zero] at hn
  have hf := fine F h V
  rw [hv,Whitney.wilson,he,hn] at hf
  exact hf

theorem cost (e : i ≠ j) (h : Wave j t f) :
    schur (edge i f) = ratio t * energy (edge i f) := by
  have he := multiplier e h (edge i f)
  rw [Whitney.induced,Whitney.wilson,Whitney.self,Whitney.self] at he
  exact he

theorem optimum (F : Frame i j k l) (h : Wave j t f) :
    curl (edge i (trial j k l t f)) = Whitney.minimizing N (edge i f) := by
  apply (Whitney.equality (feasible F h)).mp
  have he := fine F h (edge i (trial j k l t f))
  rw [feasible F h,Whitney.wilson,Whitney.wilson,Whitney.self,Whitney.self] at he
  rw [cost F.ij h]
  exact he

end ChargeLimit.AxialSchur
