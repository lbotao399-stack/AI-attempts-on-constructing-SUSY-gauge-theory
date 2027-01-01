import ChargeLimit.WhitneyKinetic
import ChargeLimit.LeafSample

/-! Fine clover sampling of the explicit trial field. The four branches are exactly the four coarse anchors. -/
noncomputable section
open Paper
namespace ChargeLimit.Whitney
variable {N : ℕ+} {i j k : Fin 4}

variable {b c : Bit} {x y : Lattice N}

variable {A B : Edges N} {a : Edges (N*2)} {F G : Faces N} {f g : Scalar N}

def cornerBit (b : Bit) (i : Fin 4) (s : Bool) := if s then hi b i else b

lemma retreat (x : Sites N) (h : b i = false) (s : Bool) :
    node (x-Tree.back i s) (cornerBit b i s) = node x b - Tree.back i s := by
  cases s
  · simp [Tree.back,cornerBit]
  simp only [Tree.back,cornerBit,↓reduceIte]
  rw [← step_lo _ h,eq_sub_iff_add_eq,← double,sub_add_cancel]

lemma clear (h : b i = false) (s : Bool) :
    lo (cornerBit b i s) i = b := by
  cases s <;> simp [cornerBit,lo_hi,lo_eq h]

lemma on_axis (h : i ≠ j) (F : Faces N) (x : Sites N) (s r : Bool) :
    spread F i j (Tree.start (fineSite x) i j s r) =
      F i j (Tree.start x i j s r) / 4 := by
  have hi : root i = false := rfl
  have hj : cornerBit root i s j = false := by
    cases s <;> simp [cornerBit,hi_ne h.symm,root]
  rw [Tree.start,← at_root,← retreat x hi,← retreat _ hj,spread_node,lo_comm _ i j,
    clear hj,clear hi,blend_root]
  rfl

def centered (F : Faces N) (i j : Fin 4) (x : Sites N) :=
  (1/4:ℝ) * ∑ s, ∑ r, F i j (Tree.start x i j s r)

theorem sample_spread (A : Edges N) (i j : Fin 4) :
    (4:ℝ) • Tree.sample (spread (curl A)) i j = centered (curl A) i j := by
  funext x
  by_cases h : i = j
  · subst j
    simp [Tree.sample,centered,diag,spread,lookup,blend]
  simp only [Pi.smul_apply,smul_eq_mul,Tree.sample,centered,on_axis h,← Finset.sum_div]
  ring

end ChargeLimit.Whitney
