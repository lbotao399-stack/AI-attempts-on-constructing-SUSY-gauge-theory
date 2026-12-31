import ChargeLimit.ChartPanel

/-! A countable signed lattice test for spatial rotations, small
Euclidean rotations that keep the order and those comparing the
two sides of an adjacent change of order. The allowed interval
can depend on the order and need not be specified beforehand. -/
noncomputable section
open Paper Filter
open scoped Topology
namespace ChargeLimit.Rotation
open Ordered Physical Physical.Frames Reconstruction
variable {k : ℕ} {D : Data} {L : Regulators} {P : ∀ k, Patch k}

def width (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)

lemma width_pos (n : ℕ) : 0 < width n := by unfold width; positivity

lemma in_chamber {A : Spin} (h : SpatialSpin A) {x : Points k} (hx : x ∈ chamber k) :
    Physical.Frames.L A ∘ x ∈ chamber k := by
  intro i j hij
  simp only [Function.comp_apply,h.time]
  exact hx i j hij

inductive Compare (k n : ℕ) : Reading k → Reading k → Prop
  | spatial (A : Spin) (ha : SpatialSpin A) (l : Fin k → Paper.Field)
      (x : Points k) (hx : x ∈ chamber k) :
      Compare k n (single l ⟨x,hx⟩) (⟨_,in_chamber ha hx⟩,matrix A l)
  | fixed (l : Fin k → Paper.Field) (θ : ℝ) (ht : |θ| < width n)
      (x : Points k) (hx : x ∈ chamber k) (hy : rotate θ ∘ x ∈ chamber k) :
      Compare k n (single l ⟨x,hx⟩) (turned l θ id x hy 1)
  | crossed (l : Fin k → Paper.Field) (i j : Fin k) (hij : i.val+1=j.val)
      (θ : ℝ) (hp : 0 < θ) (ht : θ < width n) (x : Points k)
      (hx : rotate θ ∘ x ∈ chamber k) (hy : rotate (-θ) ∘ x ∘ Equiv.swap i j ∈ chamber k) :
      Compare k n (turned l θ id x hx 1)
        (turned (l ∘ Equiv.swap i j) (-θ) (Equiv.swap i j) x hy (phase (l i) (l j)))

def panel (k n : ℕ) : Comparisons k := {p | Compare k n p.1 p.2}

def ChartTests (L : Regulators) : Prop := ∀ k, ∃ n, Compares L (panel k n)
def SymmetricCharts (D : Data) : Prop := ∀ k, ∃ n, EqualValues D (panel k n)

theorem chart_tests_iff (h : Sampled P L) : ChartTests L ↔ SymmetricCharts L.table := by
  obtain ⟨hc,hd⟩ := sampled_regular h
  exact forall_congr' fun _ => exists_congr fun _ => compares_iff hc hd _

lemma SymmetricCharts.isotropic (h : SymmetricCharts D) : Isotropic D := by
  intro A ha k l x hx
  obtain ⟨n,he⟩ := h k
  have hh := he (single l ⟨x,hx⟩) _ (Compare.spatial A ha l x hx)
  rw [value_single] at hh
  exact hh

lemma SymmetricCharts.angular (h : SymmetricCharts D) : Angular D := by
  constructor
  · intro k l
    obtain ⟨n,he⟩ := h k
    have ha : ∀ᶠ θ in 𝓝 (0:ℝ), |θ| < width n :=
      continuous_abs.continuousAt.eventually (gt_mem_nhds (by simpa using width_pos n))
    filter_upwards [ha] with θ ht
    intro x hx hy
    have hh := he (single l ⟨x,hx⟩) (turned l θ id x hy 1) (Compare.fixed l θ ht x hx hy)
    rwa [value_single,value_turned,one_mul] at hh
  intro k l i j hij
  obtain ⟨n,he⟩ := h k
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds (width_pos n))] with θ hp ht
  intro x hx hy
  have hh := he (turned l θ id x hx 1)
    (turned (l ∘ Equiv.swap i j) (-θ) (Equiv.swap i j) x hy (phase (l i) (l j)))
    (Compare.crossed l i j hij θ hp ht x hx hy)
  rwa [value_turned,one_mul,value_turned] at hh

theorem ChartTests.rows (h : ChartTests L) (hs : Sampled P L) : RowChecks (decoded P L) := by
  have he := (chart_tests_iff hs).mp h
  exact hs.rows he.isotropic he.angular

end ChargeLimit.Rotation
