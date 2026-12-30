import ScalarCentering.Mirror

/-! Transport through a physical reflection at a link plane. The profile
and target actions may include conjugation or a change of directions. -/
namespace ScalarCentering

variable {n m : ℕ} [NeZero n] [NeZero m] {b : ℝ} {i : Axis} {j : ℤ}
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {P : E →ₗ[ℝ] E} {Q : G →ₗ[ℝ] G}
    {c : Density m E G} {f g : Point → E}

def Reflected (n : ℕ) [NeZero n] (b : ℝ) (i : Axis) (j : ℤ)
    (P : E →ₗ[ℝ] E) (f g : Point → E) : Prop :=
  ∀ y : Grid n, g (site b y) = P (f (site b (reflect i j y)))

def Respects (i : Axis) (P : E →ₗ[ℝ] E) (Q : G →ₗ[ℝ] G) (c : Density m E G) : Prop :=
  ∀ r v, c r (P v) = Q (c (reflect i 0 r) v)

theorem original_action (hc : Respects i P Q c)
    (hg : Reflected (n*m) b i (j*m) P f g) :
    raw n b c g = Q (raw n b c f) := by
  unfold raw
  rw [map_smul, map_sum]
  congr 1
  refine Fintype.sum_equiv (mirror _ i (j*m)) _ _ ?_
  intro y
  simp only [mirror, Equiv.coe_fn_mk, hg y, cell_mirror]
  exact hc _ _

theorem mean_action (hc : Respects i P Q c)
    (hg : Reflected (n*m) b i j P f g) :
    averaged n b c g = Q (averaged n b c f) := by
  have hf : fineTotal (n*m) b g = P (fineTotal (n*m) b f) := by
    unfold fineTotal
    rw [map_smul, map_sum]
    congr 1
    exact Fintype.sum_equiv (mirror _ i j) _ _ hg
  unfold averaged mean
  rw [hf, map_smul, map_sum]
  congr 1
  exact Fintype.sum_equiv (mirror _ i 0) _ _ (fun r => hc r _)

/-- On all levels before s only the uniform part is used. It is equivariant
for every choice of reflected origin, even if s is far finer. -/
theorem mark_action {X : Box} {N s : ℕ} {R : Levels X N E G} (hL : Odd X.L)
    (hs : s ≤ N) (hj : Odd j) (hc : ∀ t < N, Respects i P Q (R.c t))
    (hg : Reflected (X.n N) (X.a N) i (j * X.m s N) P f g) (lead : G) :
    kept R g s (Q lead) - translated R g (Q lead) =
      Q (kept R f s lead - translated R f lead) := by
  have at_level (t : ℕ) (ht : t < N) :
      Reflected (X.n t * X.m t N) (X.a N) i (j * X.m s N) P f g := by
    simpa only [same_cutoff X ht.le] using hg
  have hu (t : ℕ) (ht : t < N) : uniform R g t = Q (uniform R f t) :=
    mean_action (hc t ht) (at_level t ht)
  have ho (t : ℕ) (ht : t ∈ Finset.Ico s N) : original R g t = Q (original R f t) := by
    obtain ⟨hst, htN⟩ := Finset.mem_Ico.mp ht
    obtain ⟨k, _, he⟩ := link_alignment hL hst htN.le hj
    have hr := at_level t htN
    rw [he] at hr
    exact original_action (hc t htN) hr
  rw [mark_split R g hs, mark_split R f hs, map_sub, map_sum, map_sum]
  congr 1
  · exact Finset.sum_congr rfl fun t ht => hu t (lt_of_lt_of_le (Finset.mem_range.mp ht) hs)
  · apply Finset.sum_congr rfl
    intro t ht
    unfold fluctuation
    rw [map_sub, ho t ht, hu t (Finset.mem_Ico.mp ht).2]

end ScalarCentering

#print axioms ScalarCentering.original_action
#print axioms ScalarCentering.mean_action
#print axioms ScalarCentering.mark_action
