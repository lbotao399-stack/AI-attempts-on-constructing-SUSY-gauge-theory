import ChargeLimit.OptAlgebra

/-! Recover full path differentiability from the complete secant limit and compose along subfilters. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Optimum
open Tree (Mat Vec Tangent Links block kinetic effective)
variable {N : ℕ+} {i j : Fin 4} {x : Lattice N} {l : Filter ℝ}

variable {f g : ℝ → SU2} {X Y : Mat} {v w : Vec}

abbrev Flow (l : Filter ℝ) (f : ℝ → SU2) (v : Vec) := Slope l f (Tree.gen v)

theorem starts (h0 : f 0 = 1) (h : Slope (𝓝[≠] 0) f X) : Tree.Starts f X := by
  refine ⟨h0,fun i j => ?_⟩
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have he := ((continuous_id (X:=Mat)).matrix_elem i j).continuousAt (x:=X) |>.tendsto.comp h
  exact he.congr' (Eventually.of_forall fun t => by simp [secant,h0])

lemma combine (h : Flow l f v) (k : Flow l g w) (ha : Approach l) :
    Flow l (fun t => f t * g t) (v+w) := by
  unfold Flow
  rw [Tree.add]
  exact h.product k ha

lemma reverse (h : Flow l f v) :
    Flow l (fun t => (f t)⁻¹) (-v) := by
  unfold Flow
  rw [Tree.neg,← Tree.skew]
  exact h.inverse

lemma unique [l.NeBot] (h : Flow l f v) (k : Flow l f w) : v = w :=
  Tree.injective (tendsto_nhds_unique h k)

lemma still (h : ∀ᶠ t in l, f t = 1) : Flow l f 0 := by
  have he : Tree.gen 0 = 0 := by simp [Tree.gen]
  unfold Flow Slope
  rw [he]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h] with t ht
  simp [secant,ht]

lemma replace (h : Flow l f v) (he : ∀ᶠ t in l, f t = g t) : Flow l g v := by
  refine (show Tendsto (secant f) l _ from h).congr' ?_
  filter_upwards [he] with t ht
  simp only [secant,ht]

end ChargeLimit.Optimum
