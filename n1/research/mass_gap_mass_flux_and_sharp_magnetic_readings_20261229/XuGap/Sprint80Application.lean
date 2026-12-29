import XuGap.Sprint80Plateau
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Gap Application (1) and a common realization -/

noncomputable section
open Filter Topology MeasureTheory
namespace XuGap.Sprint80.Boxes

variable {B : Boxes} {t : Spin} {z : Entry t} {x : ℝ} {f : ℕ → ℕ}

/-- Index 0 is dropped in the sum starting at 1. Even a predetermined
shift varying with n is allowed in the integral bound. -/
theorem Source.unitBound (h : B.Source) {s : ℕ → ℕ} (hs : B.Budget s) (l : ℕ → ℕ) :
    (∫ x, ∑' n : ℕ, |B.e (s (n+1)) (l n) x| ∂B.inner) ≤ 1 := by
  let F := fun (n : ℕ) (x : ℝ) => |B.e (s (n+1)) (l n) x|
  have hF (n : ℕ) : Integrable (F n) B.inner :=
    ((h.energy _ _).mono_measure B.inner_le).abs
  have hle : ∀ n : ℕ, (∫ x, F n x ∂B.inner) ≤ (1:ℝ) / 2 / 2^n := by
    intro n
    apply ((h.abs_le_cost _ _).trans (hs.energyError (n+1)).le).trans
    rw [pow_succ', one_div, inv_pow, div_eq_mul_inv]
  have hsum : Summable fun n => ∫ x, F n x ∂B.inner :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => abs_nonneg _) hle (summable_geometric_two' 1)
  have hn : Summable fun n => ∫ x, ‖F n x‖ ∂B.inner := by
    simpa only [F, Real.norm_eq_abs, abs_abs] using hsum
  change (∫ x, ∑' n, F n x ∂B.inner) ≤ 1
  rw [← integral_tsum_of_summable_integral_norm hF hn]
  exact (hsum.tsum_le_tsum hle (summable_geometric_two' 1)).trans_eq (tsum_geometric_two' 1)

/-- Absolute summability is preserved for the flux of a common refinement. -/
theorem Selected.fluxSeries (q : B.Selected x f) (h : B.Source)
    {m a : ℕ → ℝ} (w : B.Reading x f m a) {A : ℝ} (ha : Tendsto a atTop (𝓝 A)) :
    Summable fun n => |m n| := by
  obtain ⟨C,hC⟩ := ha.bddAbove_range
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_) ((q.series 0).mul_left C)
  have hh : |m n| = a n * |B.e (f n) 0 x| := by
    rw [q.identify h w, abs_div, abs_neg, abs_of_pos (w.pos n), mul_div_cancel₀ _ (w.pos n).ne']
  exact hh.le.trans (mul_le_mul_of_nonneg_right (hC ⟨n,rfl⟩) (abs_nonneg _))

/-- A physical construction can supply a further common refinement after x.
It supplies no zero value, no series estimate and no limiting energy. -/
def Realizes (B : Boxes) (z : Entry t) (x : ℝ) (f : ℕ → ℕ) : Prop :=
  ∃ j : ℕ → ℕ, StrictMono j ∧ Nonempty (B.Plateau z x (f ∘ j))

/-- Keep a single nonzero entry fixed before s. The exceptional set for
availability of physical probes can depend on s. The supplied probes
are retained in the conclusion with both of their iterated limits. -/
theorem Inputs.application (d : B.Inputs t) (z : Entry t)
    (supply : ∀ s, B.Budget s → ∀ᵐ x ∂B.inner, ∀ k : ℕ → ℕ, StrictMono k →
      B.Selected x (s ∘ k) → B.Realizes z x (s ∘ k)) :
    ∃ s, B.Budget s ∧
      (∫ x, ∑' n : ℕ, |B.e (s (n+1)) 0 x| ∂B.inner) ≤ 1 ∧
      ∀ᵐ x ∂B.inner, ∃ k j : ℕ → ℕ, StrictMono k ∧ StrictMono j ∧
        B.Selected x (s ∘ k) ∧ B.Selected x ((s ∘ k) ∘ j) ∧
        ∃ p : B.Plateau z x ((s ∘ k) ∘ j), (Summable fun n => |p.m n|) ∧ p.Result := by
  obtain ⟨s,hs,ha⟩ := d.source.select
  refine ⟨s,hs,d.source.unitBound hs (fun _ => 0),?_⟩
  filter_upwards [ha, supply s hs] with y hy hp
  obtain ⟨k,hk,q⟩ := hy
  obtain ⟨j,hj,⟨p⟩⟩ := hp k hk q
  have qr := q.refine hj
  exact ⟨k,j,hk,hj,q,qr,p,qr.fluxSeries d.source (readingOfWard d.independent p.ward) p.scale,
    p.solve d.source d.independent qr⟩

/-- In particular the conull statement yields a witness. The same x
appears in the construction predicate, the deficit and the probe. -/
theorem Inputs.one (d : B.Inputs t) (G : (ℕ → ℕ) → ℝ → Prop)
    (hg : ∀ s, B.Budget s → ∀ᵐ x ∂B.inner, G s x) :
    ∃ s, B.Budget s ∧ ∃ x, G s x ∧
      ∃ k, StrictMono k ∧ B.Selected x (s ∘ k) ∧
      Tendsto (fun n => B.m (s (k n)) 0 x) atTop (𝓝 0) ∧
      ∀ j : ℕ → ℕ, StrictMono j → ∀ z : Entry t,
        ∀ p : B.Plateau z x ((s ∘ k) ∘ j), p.Result := by
  obtain ⟨s,hs,ha⟩ := d.selectedPlateau G hg
  haveI : NeBot (ae B.inner) := ae_neBot.mpr B.inner_ne
  exact ⟨s,hs,ha.exists⟩

end XuGap.Sprint80.Boxes

#print axioms XuGap.Sprint80.Boxes.Source.unitBound
#print axioms XuGap.Sprint80.Boxes.Selected.fluxSeries
#print axioms XuGap.Sprint80.Boxes.Inputs.application
#print axioms XuGap.Sprint80.Boxes.Inputs.one
