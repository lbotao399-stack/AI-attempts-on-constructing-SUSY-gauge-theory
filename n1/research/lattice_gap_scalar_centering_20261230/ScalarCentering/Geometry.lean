import ScalarCentering.Scales
import ScalarCentering.Residues

namespace ScalarCentering

/-- h is the physical level-zero mesh. p is the number of level-zero
sites along one side. Bounds will be independent of p. -/
structure Box where
  h : ℝ
  p : ℕ
  L : ℕ
  hpos : 0 < h
  hle : h ≤ 1
  ppos : 0 < p
  large : 1 < L

noncomputable def Box.side (X : Box) := (X.p : ℝ) * X.h
def Box.n (X : Box) (t : ℕ) := X.p * X.L ^ t
def Box.m (X : Box) (t N : ℕ) := X.L ^ (N - t)
noncomputable def Box.a (X : Box) (t : ℕ) := mesh X.L X.h t

variable (X : Box)

instance (t : ℕ) : NeZero (X.n t) :=
  ⟨(Nat.mul_pos X.ppos (pow_pos (show 0 < X.L by linarith [X.large]) t)).ne'⟩

instance (t N : ℕ) : NeZero (X.m t N) :=
  ⟨(pow_pos (show 0 < X.L by linarith [X.large]) (N-t)).ne'⟩

theorem ratio_gt : (1 : ℝ) < X.L := by exact_mod_cast X.large

theorem ratio_pos : (0 : ℝ) < X.L := lt_trans zero_lt_one (ratio_gt X)

theorem spacing (t : ℕ) :
    0 < X.a t ∧ X.a t ≤ resolution X.L t ∧ resolution X.L t ≤ 1 :=
  mesh_hierarchy (ratio_gt X) X.hpos X.hle t

theorem side_at (t : ℕ) : X.side = X.n t * X.a t := by
  have h := ratio_pos X
  rw [Box.side, Box.n, Box.a, mesh_formula]
  push_cast
  field_simp
  ring

theorem same_cutoff {t N : ℕ} (ht : t ≤ N) : X.n t * X.m t N = X.n N := by
  rw [Box.n, Box.m, Box.n, mul_assoc, ← pow_add, Nat.add_sub_of_le ht]

theorem mesh_ratio {t N : ℕ} (ht : t ≤ N) : X.a t = X.m t N * X.a N := by
  have he := (side_at X t).symm.trans (side_at X N)
  rw [← same_cutoff X ht, Nat.cast_mul, mul_assoc] at he
  exact mul_left_cancel₀ (by exact_mod_cast (NeZero.ne (X.n t)) : (X.n t : ℝ) ≠ 0) he

end ScalarCentering

#print axioms ScalarCentering.ratio_gt
#print axioms ScalarCentering.ratio_pos
#print axioms ScalarCentering.spacing
#print axioms ScalarCentering.side_at
#print axioms ScalarCentering.same_cutoff
#print axioms ScalarCentering.mesh_ratio
