import ChargeLimit.SlideSmooth

/-! The background is multiplied only on the free links. The resulting coordinates preserve the exact Haar integral. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Model
open Tree (Tangent)
open Forest (optimum)
open Laplace (point Ambient)
open Haar (Edge)
variable {P : ℝ → GaugeField N} {A : Tree.Links N} {D : Tree.Links (N*2)}

def field (P : ℝ → GaugeField N) (A : Tree.Links N) (t : ℝ) (F : Space N) :=
  fill (P t) (shift A t * F)

lemma field_zero (k : Tangent P A) (F : Space N) : field P A 0 F = fill 1 F := by
  rw [field,k.cold,start,one_mul]

lemma field_one (P : ℝ → GaugeField N) (A : Tree.Links N) (t : ℝ) :
    field P A t 1 = path P A t := by rw [field,mul_one,path]

lemma translate (P : ℝ → GaugeField N) (A : Tree.Links N) (t : ℝ) (F : Space N) :
    field P A t F = path P A t * fill 1 F := by
  funext e
  rw [field,path,Pi.mul_apply]
  rcases TreeHaar.cases_edge e with ⟨p,rfl⟩ | ⟨p,rfl⟩ | ⟨p,rfl⟩
  · simp only [TreeHaar.branch_fill,mul_one]
  · simp only [TreeHaar.last,Pi.one_apply,mul_one]
  simp only [TreeHaar.free,Pi.mul_apply]

def base (F : Space N) : Fields N := point (fill 1 F)

lemma base_cont (N : ℕ+) : Continuous (base (N:=N)) :=
  (Laplace.point_cont _).comp (TreeHaar.section_cont _)

def deform (P : ℝ → GaugeField N) (A : Tree.Links N) (g : Fields N → ℝ) : Mark N :=
  fun t F => g (matrices P A t * base F)

lemma deform_eq (P : ℝ → GaugeField N) (A : Tree.Links N) (g : Fields N → ℝ)
    (t : ℝ) (F : Space N) : deform P A g t F = g (point (field P A t F)) := by
  rw [translate]
  rfl

theorem coordinates (P : ℝ → GaugeField N) (A : Tree.Links N) (t β : ℝ) (hc : IsCutoff c) :
    partition β c (P t) = ∫ F, Laplace.integrand β c (P t) (shift A t * F) ∂law (Free N) := by
  rw [Laplace.partition,← (Haar.left (shift A t)).map_eq,
    integral_map (Haar.left (shift A t)).measurable.aemeasurable
      (Laplace.int_cont _ hc _).aestronglyMeasurable,(Haar.left (shift A t)).map_eq]

end Model

end ChargeLimit.Thermal
