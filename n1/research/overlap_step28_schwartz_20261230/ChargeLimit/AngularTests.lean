import ChargeLimit.RotationCharts
import ChargeLimit.CompactExchange

/-! Rotations of the ordered Euclidean numbers. The first comparison
keeps the order. The second compares charts that differ by one adjacent
transposition. All evaluations are at strict dates in each chart. -/
noncomputable section
open Paper Filter
open scoped Topology
namespace ChargeLimit.Rotation
open Ordered Reconstruction
variable {k : ℕ} {D : Data} {l : Fin k → Paper.Field} {θ : ℝ}

def rotated (D : Data) (l : Fin k → Paper.Field) (θ : ℝ) (σ : Fin k → Fin k) (x : Points k) :=
  ∑ m, Wedge.weight (angle θ) l m * D.point m (rotate θ ∘ x ∘ σ)

def FixedOrder (D : Data) (l : Fin k → Paper.Field) (θ : ℝ) : Prop :=
  ∀ x ∈ chamber k, rotate θ ∘ x ∈ chamber k → D.point l x = rotated D l θ id x

def Crossed (D : Data) (l : Fin k → Paper.Field) (i j : Fin k) (θ : ℝ) : Prop :=
  ∀ x : Points k, rotate θ ∘ x ∈ chamber k →
    rotate (-θ) ∘ x ∘ Equiv.swap i j ∈ chamber k →
      rotated D l θ id x = phase (l i) (l j) *
        rotated D (l ∘ Equiv.swap i j) (-θ) (Equiv.swap i j) x

structure Angular (D : Data) : Prop where
  fixed : ∀ {k} (l : Fin k → Paper.Field), ∀ᶠ θ in 𝓝 (0:ℝ), FixedOrder D l θ
  crossed : ∀ {k} (l : Fin k → Paper.Field) (i j : Fin k), i.val + 1 = j.val →
    ∃ᶠ θ in 𝓝[>] (0:ℝ), Crossed D l i j θ

def expanded (D : Data) (l : Fin k → Paper.Field) (s : ℂ) (z : ComplexPoints k) :=
  ∑ m, Wedge.weight s l m * D.extension m (Wedge.move s z)

def along (D : Data) (l : Fin k → Paper.Field) (θ : ℝ) (σ : Fin k → Fin k)
    (z : ComplexPoints k) := expanded D l (angle θ) (z ∘ σ)

lemma along_diff (h : Ordered.Regular D) (l : Fin k → Paper.Field) (θ : ℝ)
    (σ : Fin k → Fin k) : DifferentiableOn ℂ (along D l θ σ) (window θ σ) := by
  unfold along expanded
  apply DifferentiableOn.fun_sum
  intro m _
  exact ((h.provides m).1.comp (chart_diff θ σ).differentiableOn (fun _ hx => hx)).const_mul _

lemma point_eq (h : Ordered.Regular D) (l : Fin k → Paper.Field) {x : Points k}
    (hx : x ∈ chamber k) : D.point l x = D.extension l (euclidean x) :=
  ((h.provides l).sample_tendsto hx).limUnder_eq

lemma along_eq (h : Ordered.Regular D) (l : Fin k → Paper.Field) (θ : ℝ)
    (σ : Fin k → Fin k) (x : Points k) (hx : euclidean x ∈ window θ σ) :
    along D l θ σ (euclidean x) = rotated D l θ σ x := by
  refine Finset.sum_congr rfl fun m _ => congrArg (Wedge.weight (angle θ) l m * ·) ?_
  rw [point_eq h _ ((euclidean_window _ _ _).mp hx),← chart_euclidean]
  rfl

theorem FixedOrder.extend (he : FixedOrder D l θ) (h : Ordered.Regular D)
    {z : ComplexPoints k} (hz : z ∈ tube k) (ht : z ∈ window θ id) :
    D.extension l z = along D l θ id z := by
  apply line_identity ((tube_open k).inter (window_open θ id))
    (fun _ hx => ⟨interpolate_tube hz hx,window_line ht hx⟩)
    ((h.provides l).1.mono Set.inter_subset_left) ((along_diff h l θ id).mono Set.inter_subset_right)
  intro x hx
  have hp := (chamber_iff x).mpr hx.1
  rw [along_eq h _ _ _ _ hx.2,← point_eq h _ hp]
  exact he x hp ((euclidean_window _ _ _).mp hx.2)

theorem Crossed.extend {i j : Fin k} (he : Crossed D l i j θ) (h : Ordered.Regular D)
    {z : ComplexPoints k} (ha : z ∈ window θ id)
    (hb : z ∈ window (-θ) (Equiv.swap i j)) :
    along D l θ id z = phase (l i) (l j) *
      along D (l ∘ Equiv.swap i j) (-θ) (Equiv.swap i j) z := by
  have hu := (window_open θ (id : Fin k → Fin k)).inter (window_open (-θ) (Equiv.swap i j))
  refine line_identity hu (fun _ hx => ⟨window_line ha hx,window_line hb hx⟩)
    ((along_diff h l θ id).mono Set.inter_subset_left)
    (((along_diff h _ _ _).mono Set.inter_subset_right).const_mul _) ?_
  intro x hx
  rw [along_eq h _ _ _ _ hx.1,along_eq h _ _ _ _ hx.2]
  exact he x ((euclidean_window _ _ _).mp hx.1) ((euclidean_window _ _ _).mp hx.2)

end ChargeLimit.Rotation
