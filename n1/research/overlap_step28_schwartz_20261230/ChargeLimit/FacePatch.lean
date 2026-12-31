import ChargeLimit.ChartChord
import ChargeLimit.TiedHeight

/-! Transfer equality on an open piece of a translated real slice
to an open Euclidean piece at a common point. The intermediate
paths need only lie inside the actual intersection of charts. -/
noncomputable section
open Paper Complex Filter Set
open scoped Topology
namespace ChargeLimit.Rotation
open Ordered
variable {k : ℕ} {p x : Points k} {j : Fin k}

def bridge (p y : Points k) (s : ℂ) : ComplexPoints k :=
  fun a μ => if μ = 3 then euclidean p a μ - s * ((y a μ:ℂ) - p a μ) else y a μ

def across (x p y : Points k) (s : ℝ) : Points k :=
  fun a => WithLp.toLp 2 (fun μ =>
    x a μ + (if μ = 3 then -s else 1) * (y a μ - p a μ))

lemma bridge_continuous (p : Points k) : Continuous (fun q : ℂ × Points k => bridge p q.2 q.1) := by
  refine continuous_pi fun a => continuous_pi fun μ => ?_
  unfold bridge
  split <;> fun_prop

lemma across_continuous (x p : Points k) :
    Continuous (fun q : ℝ × Points k => across x p q.2 q.1) := by
  refine continuous_pi fun a => ?_
  unfold across
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp (continuous_pi fun μ => ?_)
  split <;> fun_prop

lemma bridge_diff (p y : Points k) : Differentiable ℂ (bridge p y) := by
  refine differentiable_pi.mpr fun a => differentiable_pi.mpr fun μ => ?_
  unfold bridge
  split <;> fun_prop

lemma bridge_end (p y : Points k) : bridge p y I = euclidean y := by
  funext a μ
  by_cases h : μ=3 <;> simp [bridge,euclidean,h]
  ring

lemma bridge_const (p : Points k) (s : ℂ) : bridge p p s = euclidean p := by
  funext a μ
  by_cases h : μ=3 <;> simp [bridge,euclidean,h]

lemma bridge_real (hp : tied j 1 0 x = euclidean p) (y : Points k) (s : ℝ) :
    bridge p y s = tied j 1 0 (across x p y s) := by
  funext a μ
  have he := congrFun (congrFun hp a) μ
  by_cases h : μ=3
  · simp only [bridge,if_pos h,← he]
    simp [tied,shifted,across,h,layer]
    ring
  simp [tied_space _ _ _ _ _ h,euclidean,h] at he
  simp [bridge,tied_space _ _ _ _ _ h,h,across,he]

lemma bridge_near {U : Set (ComplexPoints k)} (ho : IsOpen U) (hp : euclidean p ∈ U) :
    ∀ᶠ y in 𝓝 p, MapsTo (bridge p y) (segment ℝ 0 I) U := by
  have hs : segment ℝ 0 I ×ˢ ({p} : Set (Points k)) ⊆
      (fun q : ℂ × Points k => bridge p q.2 q.1) ⁻¹' U := by
    rintro ⟨s,y⟩ ⟨_,hy⟩
    change y = p at hy
    simpa [hy,bridge_const] using hp
  have hc : IsCompact (segment ℝ 0 I) := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨u,v,_,hv,hu,hp',hh⟩ := generalized_tube_lemma hc
    isCompact_singleton (ho.preimage (bridge_continuous p)) hs
  filter_upwards [hv.mem_nhds (hp' (mem_singleton p))] with y hy
  exact fun s hs => hh (show (s,y) ∈ u ×ˢ v from ⟨hu hs,hy⟩)

end ChargeLimit.Rotation
