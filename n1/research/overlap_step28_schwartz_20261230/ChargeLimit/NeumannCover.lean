import ChargeLimit.NeumannCell

/-! Exact finite tiling and common Lebesgue volume. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Brascamp.Mesh

variable {I : Type} {n : ℕ+} {r h κ : ℝ}
variable {k l : Key I n} {x y : Space I} {i j : I}

lemma cover (I : Type) (hr : 0 < r) (n : ℕ+) :
    domain I r = ⋃ k : Key I n, tile r k := by
  refine Set.Subset.antisymm ?_ (iUnion_subset (inside hr))
  intro x hx
  let p := fun i => (x i+r)/width r n
  have hw := width_pos hr n
  have ha (i) : 0 ≤ p i :=
    div_nonneg (by linarith only [(hx i (mem_univ _)).1]) hw.le
  have hb (i) : p i < n.val := (div_lt_iff₀ hw).mpr
    (by rw [width_eq]; linarith only [(hx i (mem_univ _)).2])
  let k : Key I n := fun i => (⌊p i⌋₊ : ZMod n.val)
  refine mem_iUnion.mpr ⟨k,fun i _ => ?_⟩
  have hk : (k i).val = ⌊p i⌋₊ :=
    (ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt ((Nat.floor_lt (ha i)).mpr (hb i)))
  have hl := (le_div_iff₀ hw).mp (Nat.floor_le (ha i))
  have hu := (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one (p i))
  simp only [mem_Ico,point,hk]
  constructor <;> linarith

variable [Fintype I]

lemma measurable (r : ℝ) (k : Key I n) : MeasurableSet (tile r k) :=
  (measurableSet_pi (Set.countable_univ : (univ : Set I).Countable)).mpr
    (Or.inl fun _ _ => measurableSet_Ico)

lemma volume_tile (r : ℝ) (k : Key I n) :
    volume (tile r k) = (ENNReal.ofReal (width r n)) ^ Fintype.card I := by
  rw [tile,volume_pi_pi]
  simp [Real.volume_Ico]

lemma real_tile (hr : 0 < r) (k : Key I n) :
    volume.real (tile r k) = width r n ^ Fintype.card I := by
  rw [Measure.real,volume_tile,ENNReal.toReal_pow,ENNReal.toReal_ofReal (width_pos hr n).le]

end ChargeLimit.Brascamp.Mesh
