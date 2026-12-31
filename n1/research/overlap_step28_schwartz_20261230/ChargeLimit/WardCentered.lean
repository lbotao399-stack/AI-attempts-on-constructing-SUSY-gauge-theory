import ChargeLimit.WardApproach

/-! The common time offset is removed *before* passing to
the ordered limit. The height of the reflection plane is free. -/
noncomputable section
open Paper Filter Set MeasureTheory Complex
open scoped SchwartzMap Topology ContDiff InnerProductSpace
namespace ChargeLimit.LatticeWard
open Ordered
open Physical (partialTest)
variable {T : QuantumTheory} {L : Regulators} {k : ℕ}
open Physical (kin vacuum divCurrent partial_eq partial_compact TestFamily conserved)
open Tubes
variable {D : Data} {a b : Paper.Field} {f g : Test} {z y : ℂ} {α : Fin 4} {t : ℝ}

def wave (t : ℝ) (n : ℕ) (hf : HasCompactSupport (⇑f)) :=
  waveTest n (advance_compact (-t) hf)

lemma centered (W : IsWightman T) (a b : Paper.Field) (h : PairOrder f g) (t : ℝ) :
    Tendsto (fun n => ⟪T.vacuum,(T.field a (wave t n h.left)
      (T.field b (wave t n h.right) (vacuum (kin W))) : T.H)⟫_ℂ)
      atTop (𝓝 (pairAt (sector T) a b f g)) := by
  let l := append (first a) b
  have p : WightmanData (sector T) := numbers_of_sector W (fun _ _ _ _ => rfl)
  refine (phase_limit W (l:=l) h.compact2 h.ordered2).congr ?_
  intro n
  rw [← sector_moment W,← p.cut_advance l h.compact2 n (-t),sector_moment W]
  simp only [cutWord,tuple,List.ofFn_succ,List.ofFn_zero]
  rfl

def across (t : ℝ) (g : Test) := advance (2*t) (reflect g)

lemma across_compact (t : ℝ) (hg : HasCompactSupport (⇑g)) :
    HasCompactSupport (⇑(across t g)) := advance_compact _ (reflect_compact hg)

lemma wave_across (t : ℝ) (hg : HasCompactSupport (⇑g)) (n : ℕ) :
    wave t n (across_compact t hg) = mirror (wave t n hg) := centered_test hg t n

def Early (t : ℝ) (g : Test) := HasCompactSupport (⇑g) ∧ ∀ y ∈ tsupport g, y 3 < t
def Late (t : ℝ) (f : Test) := HasCompactSupport (⇑f) ∧ ∀ x ∈ tsupport f, t < x 3

lemma before (hf : Late t f) (hg : Early t g) : PairOrder f g :=
  ⟨hf.1,hg.1,fun x hx y hy => (hg.2 y hy).trans (hf.2 x hx)⟩

lemma Early.across (hg : Early t g) : Late t (across t g) := by
  refine ⟨across_compact t hg.1,fun x hx => ?_⟩
  have hu := hg.2 _ (reflect_support (advance_support hx))
  simp only [theta_time,PiLp.sub_apply,tick_time] at hu
  linarith

lemma Late.across (hf : Late t f) : Early t (across t f) := by
  refine ⟨across_compact t hf.1,fun x hx => ?_⟩
  have hu := hf.2 _ (reflect_support (advance_support hx))
  simp only [theta_time,PiLp.sub_apply,tick_time] at hu
  linarith

lemma Early.diff (hg : Early t g) (μ : Fin 4) : Early t (partialTest g μ) :=
  ⟨partial_compact hg.1 μ,fun _ hx => hg.2 _ (SchwartzMap.tsupport_lineDerivOp_subset _ g hx)⟩

end ChargeLimit.LatticeWard
