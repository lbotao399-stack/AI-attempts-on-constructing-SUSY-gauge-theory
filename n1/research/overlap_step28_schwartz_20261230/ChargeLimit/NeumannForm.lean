import ChargeLimit.NeumannBend

/-! Directional forms and their homogeneity. The weights act on the first slot. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Brascamp.Mesh

variable {I : Type} {n : ℕ+} {r h κ : ℝ}
variable {k l : Key I n} {x y : Space I} {i j : I}
variable [Fintype I] {F G : ℝ → Space I → ℝ} {f g : Space I → ℝ}
variable {V : Space I → ℝ} {m : I → ℝ} {v : Space I}

def Strong (r κ : ℝ) (m : I → ℝ) (V : Space I → ℝ) : Prop :=
  ∀ x ∈ closedBall 0 r, ∀ v : Space I, v ≠ 0 →
    κ * (∑ i, m i * (v i)^2) < hess V x (m * v) v

def size (m : I → ℝ) (V : Space I → ℝ) (h : ℝ) (x v : Space I) :=
  ∑ i, m i * (rate V i h x * (v i)^2)

def flux (m : I → ℝ) (V : Space I → ℝ) (h : ℝ) (x v : Space I) :=
  ∑ i, m i * (rate V i h x * v i * ∑ j, bend V i j h x * v j)

lemma size_smul (t : ℝ) :
    size m V h x (t • v) = t^2 * size m V h x v := by
  simp only [size,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma flux_smul (t : ℝ) :
    flux m V h x (t • v) = t^2 * flux m V h x v := by
  simp only [flux,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma axes (v : Space I) : (∑ i, v i • axis i) = v := by
  ext i
  simp [Finset.sum_apply,axis,Pi.single_apply]

lemma expand (H : Space I →L[ℝ] Space I →L[ℝ] ℝ) (m v : Space I) :
    (∑ i, m i * (v i * ∑ j, H (axis i) (axis j) * v j)) = H (m * v) v := by
  calc
    _ = H (∑ i, (m * v) i • axis i) (∑ j, v j • axis j) := by
      simp only [map_sum,map_smul,sum_apply,smul_apply,
        Pi.mul_apply,smul_eq_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by rw [axes,axes]

end ChargeLimit.Brascamp.Mesh
