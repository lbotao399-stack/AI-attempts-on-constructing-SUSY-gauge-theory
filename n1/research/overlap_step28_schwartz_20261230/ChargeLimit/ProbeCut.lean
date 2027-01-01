import ChargeLimit.ProbeEnergy
import ChargeLimit.ProbeRelative

/-! Control the complete cutoff product by its value at zero on small displacements, and by an exponential in volume elsewhere. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Laplace.Probe

open scoped ContDiff

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord Face faces)
open Chart (Box field slot link)
open Tree (Mat Vec)
open FreeHessian (shifted readL)
variable {N : ℕ+} {β r R s C K D κ : ℝ} {c : SU2 → ℝ} {X W : Chart.Field N}
  {V : GaugeField N} {Y : Links (Free N)} {p : Face N}


open Gibbs (distSq m)
variable {H : Force.Collar c}

def onFace (H : Force.Collar c) (p : Face N) (Y : Links (Free N)) (X : Chart.Field N) :=
  cut H (readL p X,stamp p Y)

lemma at_identity (H : Force.Collar c) : cut H 0 = c 1 := by
  rw [H.eq,cut]
  congr 1
  simp [trace,slotValue,Tree.realTrace_apply,Force.tr]

structure Guard (H : Force.Collar c) where
  r : ℝ
  b : ℝ
  k : ℝ
  pos : 0 < r
  large : 1 ≤ b
  scale : 1 ≤ k
  nearby : ∀ {N : ℕ+} {Y : Links (Free N)} {X : Chart.Field N} {p : Face N},
    p ∈ faces N → distSq Y 1 ≤ r → ‖X‖ ≤ 1 →
      Jet (onFace H p Y) X (onFace H p Y 0 * Real.exp (k * ‖X‖)) k
  all : ∀ {N : ℕ+} {Y : Links (Free N)} {X : Chart.Field N} (p : Face N),
    ‖X‖ ≤ 1 → Jet (onFace H p Y) X b 1

theorem guards (H : Force.Collar c) : Nonempty (Guard H) := by
  obtain ⟨b,hb,hh⟩ := local_weight (cut_smooth H)
  let a := c 1 / 2
  have ha : 0 < a := half_pos H.valid.one
  have he : ∀ᶠ z in 𝓝 0, a < cut H z :=
    (cut_smooth H).continuous.continuousAt.eventually
      (lt_mem_nhds (by rw [at_identity]; exact half_lt_self H.valid.one))
  obtain ⟨r,hr,hcut⟩ := Metric.mem_nhds_iff.mp he
  have hj {N : ℕ+} {Y : Links (Free N)} {X : Chart.Field N} (p : Face N)
      (hx : ‖X‖ ≤ 1) : Jet (onFace H p Y) X b 1 :=
    Jet.read (read_small p) (hh (readL p X) ((Chart.read_le p X).trans hx) _ (stamp_cap p Y))
  refine ⟨⟨r^2/12,b,max 1 (b/a),by positivity,hb,le_max_left _ _,?_,hj⟩⟩
  intro N Y X p hp hy hx
  apply Jet.relative ha (le_max_left _ _) _ _ (fun z hz => hj p (hz.trans hx))
  · rw [mul_comm]
    exact (div_le_iff₀ ha).mp (le_max_right _ _)
  have hz := stamp_small p hp Y
  have hd : ‖stamp p Y‖ < r := by nlinarith [sq_pos_of_pos hr]
  have hmem : (readL p 0,stamp p Y) ∈ ball (0:Box × Panel) r := by simpa using hd
  exact le_of_lt (hcut hmem)

end ChargeLimit.Laplace.Probe
