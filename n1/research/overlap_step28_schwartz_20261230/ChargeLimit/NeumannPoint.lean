import ChargeLimit.BLConnected

/-! Uniform mesh and the physical displacement of each active bond. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Brascamp.Mesh

variable {I : Type} {n : ℕ+} {r h κ : ℝ}
variable {k l : Key I n} {x y : Space I} {i j : I}

def width (r : ℝ) (n : ℕ+) := 2*r/n.val
def point (r : ℝ) (k : Key I n) : Space I := fun i => -r + (k i).val * width r n
def axis (i : I) : Space I := Pi.single i 1
def move (x : Space I) (h : ℝ) (i : I) := x + h • axis i

lemma width_pos (hr : 0 < r) (n : ℕ+) : 0 < width r n := by
  have hn : 0 < (n.val:ℝ) := by exact_mod_cast n.pos
  unfold width
  positivity

lemma width_eq (r : ℝ) (n : ℕ+) : (n.val:ℝ) * width r n = 2*r :=
  mul_div_cancel₀ _ (by exact_mod_cast n.pos.ne')

lemma shrinking (r : ℝ) : Tendsto (width r) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop)

lemma step_move (r : ℝ) (ok : (box I n).live i k) :
    point r (step i k) = move (point r k) (width r n) i := by
  funext j
  by_cases e : j = i
  · subst j
    simp only [point,move,Pi.add_apply,Pi.smul_apply,smul_eq_mul,axis,Pi.single_eq_same,
      val_step ok,Nat.cast_add,Nat.cast_one]
    ring
  simp [point,move,axis,Pi.single_eq_of_ne e,step_ne e]

lemma bounds (hr : 0 < r) (k : Key I n) (i : I) :
    -r ≤ point r k i ∧ point r k i + width r n ≤ r := by
  have hw := width_pos hr n
  have h : ((k i).val:ℝ)+1 ≤ n.val := by exact_mod_cast ZMod.val_lt (k i)
  unfold point
  exact ⟨le_add_of_nonneg_right (by positivity),by
    linarith only [mul_le_mul_of_nonneg_right h hw.le,width_eq r n]⟩

end ChargeLimit.Brascamp.Mesh
