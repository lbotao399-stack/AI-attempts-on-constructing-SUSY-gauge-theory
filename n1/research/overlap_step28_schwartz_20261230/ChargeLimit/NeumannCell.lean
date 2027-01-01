import ChargeLimit.NeumannPoint

/-! Half-open cells of the cube and the uniform distance from their sampling points. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Brascamp.Mesh

variable {I : Type} {n : ℕ+} {r h κ : ℝ}
variable {k l : Key I n} {x y : Space I} {i j : I}

def domain (I : Type) (r : ℝ) : Set (Space I) := univ.pi fun _ => Ico (-r) r

def tile (r : ℝ) (k : Key I n) : Set (Space I) :=
  univ.pi fun i => Ico (point r k i) (point r k i + width r n)

lemma belongs (hr : 0 < r) (k : Key I n) : point r k ∈ tile r k :=
  fun _ _ => ⟨le_rfl,lt_add_of_pos_right _ (width_pos hr n)⟩

lemma inside (hr : 0 < r) (k : Key I n) : tile r k ⊆ domain I r := by
  intro x hx i hi
  obtain ⟨hu,hv⟩ := hx i hi
  obtain ⟨hl,hh⟩ := bounds hr k i
  exact ⟨hl.trans hu,hv.trans_le hh⟩

lemma floor_key (hr : 0 < r) (hx : x ∈ tile r k) (i : I) :
    ⌊(x i+r)/width r n⌋₊ = (k i).val := by
  have hw := width_pos hr n
  obtain ⟨hl,hu⟩ := hx i (mem_univ i)
  unfold point at hl hu
  have hh : ((k i).val:ℝ) ≤ (x i+r) / width r n := (le_div_iff₀ hw).mpr (by linarith)
  exact (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans hh)).mpr
    ⟨hh,(div_lt_iff₀ hw).mpr (by linarith)⟩

lemma disjoint (I : Type) (hr : 0 < r) (n : ℕ+) :
    Pairwise (Function.onFun Disjoint (tile (I:=I) (n:=n) r)) := by
  intro k l e
  exact Set.disjoint_left.mpr fun _ hk hl => e (funext fun i =>
    ZMod.val_injective _ ((floor_key hr hk i).symm.trans (floor_key hr hl i)))

variable [Fintype I]

lemma radius (hr : 0 < r) : domain I r ⊆ closedBall 0 r := by
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg hr.le).mpr fun i => ?_
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨(hx i (mem_univ _)).1,(hx i (mem_univ _)).2.le⟩

lemma close (hr : 0 < r) (hx : x ∈ tile r k) : dist x (point r k) ≤ width r n := by
  rw [dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (width_pos hr n).le).mpr fun i => ?_
  obtain ⟨hl,hu⟩ := hx i (mem_univ _)
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith

end ChargeLimit.Brascamp.Mesh
