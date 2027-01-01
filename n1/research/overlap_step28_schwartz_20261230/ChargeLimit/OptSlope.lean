import ChargeLimit.TreeWilson

/-! First-order calculus along arbitrary subfilters of the punctured real neighborhood. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Optimum
open Tree (Mat Vec gen Tangent Links block kinetic effective)
variable {N : ℕ+} {i j : Fin 4} {x : Lattice N} {l : Filter ℝ}

variable {f g : ℝ → SU2} {X Y : Mat} {v w : Vec}

def Approach (l : Filter ℝ) := l ≤ 𝓝[≠] (0:ℝ)

def secant (f : ℝ → SU2) (t : ℝ) : Mat := t⁻¹ • ((f t).val - 1)

def Slope (l : Filter ℝ) (f : ℝ → SU2) (X : Mat) :=
  Tendsto (secant f) l (𝓝 X)

lemma Approach.ne (h : Approach l) : ∀ᶠ t in l, t ≠ 0 :=
  (show l ≤ 𝓝[≠] (0:ℝ) from h) self_mem_nhdsWithin

lemma Approach.zero (h : Approach l) : Tendsto (fun t => t) l (𝓝 0) :=
  tendsto_id.mono_left (le_trans h nhdsWithin_le_nhds)

theorem Slope.base (h : Slope l f X) (ha : Approach l) :
    Tendsto (fun t => (f t).val) l (𝓝 1) := by
  have he := (ha.zero.smul (show Tendsto (secant f) l _ from h)).add_const (1 : Mat)
  rw [zero_smul,zero_add] at he
  refine he.congr' ?_
  filter_upwards [ha.ne] with t ht
  rw [secant,smul_inv_smul₀ ht,sub_add_cancel]

lemma secant_product (f g : ℝ → SU2) (t : ℝ) :
    secant (fun s => f s * g s) t = secant f t * (g t).val + secant g t := by
  simp only [secant,Matrix.smul_mul,sub_mul,one_mul,← smul_add,sub_add_sub_cancel]
  rfl

theorem Slope.product (h : Slope l f X) (k : Slope l g Y) (ha : Approach l) :
    Slope l (fun t => f t * g t) (X+Y) := by
  have he := ((show Tendsto (secant f) l _ from h).mul (k.base ha)).add k
  rw [mul_one] at he
  exact he.congr' (Eventually.of_forall fun t => (secant_product f g t).symm)

lemma secant_inverse (f : ℝ → SU2) (t : ℝ) :
    secant (fun s => (f s)⁻¹) t = star (secant f t) := by
  rw [secant,secant,star_smul,star_trivial,star_sub,star_one]
  rfl

theorem Slope.inverse (h : Slope l f X) :
    Slope l (fun t => (f t)⁻¹) (star X) :=
  (show Tendsto (secant f) l _ from h).star.congr'
    (Eventually.of_forall fun t => (secant_inverse f t).symm)

lemma from_path (h : Tree.Starts f X) (ha : Approach l) : Slope l f X := by
  refine (h.matrix.tendsto_slope.mono_left ha).congr' (Eventually.of_forall fun t => ?_)
  rw [slope_def_module,sub_zero,h.initial]
  rfl

end ChargeLimit.Optimum
