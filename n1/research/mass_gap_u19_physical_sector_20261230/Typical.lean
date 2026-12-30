import PhysicalSector.Cumulant

/-! One test chosen before either lattice limit or a sector. The same
test resolves the signed value in every sector outside a set of
prescribed small probability. -/
noncomputable section
open Filter MeasureTheory GoT LatticeGap
open scoped Topology ENNReal
namespace PhysicalSector

variable {tr : Trajectory} {R : Renormalization tr} {S : Schwinger} {v : Vacua}

def Typical (R : Renormalization tr) (v : Vacua) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ (V : Fin 4 → Label) (f : Fin 4 → Test) (u : Fin 7 → E4),
      (∀ j, V j ∈ Label.dim 6) ∧ Later f ∧ (∀ i, u i 0 = 0) ∧
      (∀ᶠ i in atTop, ∀ᶠ N in atTop, dist (measured R i N V f u) signedValue < δ) ∧
      v.μ {l | δ ≤ dist (component v l V f u) signedValue} < ε

theorem typical (hs : LimitIs R S) (hv : IsLatticeLimit R v) (h : Signed v S) :
    Typical R v := by
  haveI := v.prob
  intro δ hδ ε hε
  obtain ⟨V, f, u, hV, hf, hu, avg, good⟩ := h
  let F (i : ℕ) (l : v.Λ) := component v l (V i) (f i) (u i)
  have hi (i) : AEStronglyMeasurable (F i) v.μ :=
    (iterated hv (V i) (hf i).1 (hu i)).1.aestronglyMeasurable
  have small := tendstoInMeasure_of_tendsto_ae (g := fun _ => signedValue) hi good δ hδ
  obtain ⟨n, hn, hn'⟩ := ((Metric.tendsto_nhds.mp avg δ hδ).and
    (small.eventually (gt_mem_nhds hε))).exists
  refine ⟨V n, f n, u n, hV n, hf n, hu n, ?_, hn'⟩
  obtain ⟨box, lim⟩ := hs
  let g (B : Schwinger) := differences (shifts (u n)) (fun y => B 4 (V n) (moved (f n) y)) 0
  have sp := shifts_spatial (hu n)
  have z : spatial 0 := fun _ => rfl
  have l t (ht : spatial t) := lim 4 (V n) (moved (f n) t) (moved_ordered (hf n).1 ht)
  have inner : ∀ᶠ i in atTop, Tendsto (fun N => measured R i N (V n) (f n) (u n))
      atTop (𝓝 (g (box i))) :=
    differences_box (f := fun i N y => R.corr i N (V n) (moved (f n) y))
      (g := fun i y => box i 4 (V n) (moved (f n) y)) sp z (fun t ht => (l t ht).1)
  have outer : Tendsto (fun i => g (box i)) atTop (𝓝 (g S)) :=
    differences_limit (f := fun i y => box i 4 (V n) (moved (f n) y))
      (g := fun y => S 4 (V n) (moved (f n) y)) sp z (fun t ht => (l t ht).2)
  have a : g S ∈ Metric.ball signedValue δ := hn
  filter_upwards [inner, outer.eventually (Metric.isOpen_ball.mem_nhds a)] with i t e
  exact t.eventually (Metric.isOpen_ball.mem_nhds e)

/-- A signed finite test also works in some component of any fixed full-measure set. -/
theorem common (h : Typical R v) {p : v.Λ → Prop} (hp : ∀ᵐ l ∂v.μ, p l)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (V : Fin 4 → Label) (f : Fin 4 → Test) (u : Fin 7 → E4) (l : v.Λ),
      (∀ j, V j ∈ Label.dim 6) ∧ Later f ∧ (∀ i, u i 0 = 0) ∧ p l ∧
      (∀ᶠ i in atTop, ∀ᶠ N in atTop, dist (measured R i N V f u) signedValue < δ) ∧
      dist (component v l V f u) signedValue < δ := by
  haveI := v.prob
  obtain ⟨V, f, u, hV, hf, hu, law, b⟩ := h δ hδ 1 zero_lt_one
  by_contra none
  have large : ∀ᵐ l ∂v.μ, δ ≤ dist (component v l V f u) signedValue := by
    filter_upwards [hp] with l pl
    exact le_of_not_gt fun x => none ⟨V, f, u, l, hV, hf, hu, pl, law, x⟩
  apply ne_of_lt b
  exact (measure_congr (ae_eq_univ.mpr (ae_iff.mp large))).trans measure_univ

#print axioms PhysicalSector.Typical
#print axioms PhysicalSector.typical
#print axioms PhysicalSector.common
end PhysicalSector
