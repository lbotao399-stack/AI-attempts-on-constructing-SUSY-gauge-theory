import ChargeLimit.NestedDiagonal
import ChargeLimit.IndependentConstruction
import ChargeLimit.Diagonal

/-! The microscopic action is indexed twice with one fixed cutoff.
Panel bounds need only hold beyond an outer threshold and then an
inner threshold which can depend on the outer index. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped Topology SchwartzMap
namespace ChargeLimit.Coordinates
open Ordered

abbrev Panel := Σ k : ℕ, (Fin k → Label) × ℕ

instance : Countable Panel := by unfold Panel; infer_instance

structure Grid where
  c : SU2 → ℝ
  N : Stage → ℕ+
  a : Stage → ℝ
  β : Stage → ℝ
  Z : Stage → ArrayZ

namespace Grid
variable (G : Grid) {k : ℕ}

def period (x : Stage) : ℝ := (G.N x:ℝ) * G.a x

def curve (σ : ℕ → Stage) : Scheme :=
  ⟨G.c,G.N ∘ σ,G.a ∘ σ,G.β ∘ σ,G.Z ∘ σ⟩

def valid (x : Stage) : Prop := 0 < G.a x ∧ Grading (G.Z x)

def observation (x : Stage) (p : Panel) (i : ℕ) :=
  latticeCorrelation (N:=G.N x) (G.a x) (G.β x) G.c (expand (G.Z x))
    (labels p.2.1) (sampleAt p.1 p.2.2 i).val

def bound (p : Panel) (J : Jets) (M : ℕ) (x : Stage) :=
  ∀ i, ‖G.observation x p i‖ ≤ bill J M (sampleAt p.1 p.2.2 i)

structure Scaling : Prop where
  cutoff : IsCutoff G.c
  good : ∀ᶠ x in nested, G.valid x
  spacing : Tendsto G.a nested (𝓝 0)
  length : Tendsto G.period nested atTop
  coupling : Tendsto G.β nested atTop

def Bounded : Prop := ∀ p, ∃ (J : Jets) (M : ℕ), ∀ᶠ x in nested, G.bound p J M x

def target (D : Data) (p : Panel) (i : ℕ) : ℂ :=
  D.get (labels p.2.1) (sampleAt p.1 p.2.2 i).val

def Reaches (D : Data) : Prop := ∀ p i, Tendsto (fun x => G.observation x p i) nested
  (𝓝 (target D p i))

variable {G} {σ : ℕ → Stage}

lemma curve_bound (p : Panel) {J : Jets} {M : ℕ}
    (h : ∀ᶠ t in atTop, G.bound p J M (σ t)) :
    SampleBound ((G.curve σ).full.restrict (labels p.2.1) p.2.2) := by
  apply sampleBound_iff.mpr
  intro f
  let L := (G.curve σ).full
  have he : ∀ᶠ m in atTop, ‖L.restrict (labels p.2.1) p.2.2 m f‖ ≤ bill J M f := by
    filter_upwards [h] with m hm
    exact (sample_dense _ _).induction_on f (isClosed_le
      (L.restrict (labels p.2.1) p.2.2 m).continuous.norm (bill_continuous J M)) hm
  obtain ⟨C,_,hc⟩ := bound_eventually he
  exact ⟨C,hc⟩

end Grid
end ChargeLimit.Coordinates
