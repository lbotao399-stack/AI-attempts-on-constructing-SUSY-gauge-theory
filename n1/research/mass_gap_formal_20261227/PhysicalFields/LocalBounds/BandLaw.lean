import LocalBounds.LocalLimits
import LocalBounds.BoostCore

/-!
# Closedness of the boost identity on finite bands

The identity is tested only on vectors supported in a common band
with their two boost images. Each fixed boost has a finite dilation,
which lets these four vectors exhaust the common domain together.
-/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap
open Compose Spectral Asymptotics
open Continuum

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4300

attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}

variable {Λ W : Type*} [AddCommGroup W] [Module ℝ W] {t : Continuum.Tests W}
    {F : Continuum.PointFamily m Λ} {b : ContDiffBump (0:ℝ)} {a c : Λ}
    (g : Generators m) (pos : ∀ v : D, 0 ≤ (⟪v,s.energy v⟫_ℂ).re)

local notation "lo" => 𝓝[>] (0:ℝ)

variable (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    {n : Spatial} {j : ℝ} {L : Finset UniformGradient.Chart} {v : ℂ}

variable {r e j' : ℝ} {x y : Spacetime} {U : D ≃ₗᵢ[ℂ] D}

local notation "OpH" => H →L[ℂ] H
variable {R M N : ℝ} {d d' : ℕ} {P Q : ℕ → Ops D} {A B : Ops D}


variable {X : ℝ → H →L[ℂ] H} {Y : ℕ → ℝ → H →L[ℂ] H}
    {K : ℝ} {p : ℕ}

def Compose.bandLaw (s : Sector D) (T : SL2 → H ≃ₗᵢ[ℂ] H) (n : Spatial)
    (j : ℝ) (X : ℝ → OpH) : Prop :=
  ∀ e ∈ Ioc (0:ℝ) 1, ∀ u v x y : D, T (spinBoost n e) u = (x:H) →
    T (spinBoost n e) v = (y:H) → ∀ f : ℝ, 0 < f →
    s.P f u = (u:H) → s.P f v = (v:H) → s.P f x = (x:H) → s.P f y = (y:H) →
    ⟪(u:H),X f v⟫_ℂ = packetWeight j e * ⟪(x:H),X f y⟫_ℂ

theorem Compose.local_band_law (h : X ∈ localLimits g pos F T n j R d) :
    bandLaw s T n j X := by
  obtain ⟨W,C,hW,_,wt,eq⟩ := local_limits_word g pos T h
  intro e he u v x y hx hy f hf hu hv hx' hy'
  rw [eq _ hf,wordValue,limit_point_value m hW hf,Point.matrix _ hf,Point.matrix _ hf,
    show s.cut.core hf.le u = u from Subtype.ext hu,
    show s.cut.core hf.le v = v from Subtype.ext hv,
    show s.cut.core hf.le x = x from Subtype.ext hx',
    show s.cut.core hf.le y = y from Subtype.ext hy']
  exact word_weight T m hW wt e he u v x y hx hy

theorem Compose.band_law_limit (h : ∀ i, bandLaw s T n j (Y i))
    (lim : ∀ e, 0 < e → Tendsto (fun i => Y i e) atTop (𝓝 (X e))) :
    bandLaw s T n j X := by
  intro e he u v x y hx hy f hf hu hv hx' hy'
  have a (u v : D) : Tendsto (fun i => ⟪(u:H),Y i f v⟫_ℂ) atTop (𝓝 ⟪(u:H),X f v⟫_ℂ) :=
    (((innerSL ℂ (u:H)).comp (ContinuousLinearMap.apply ℂ H (v:H))).continuous.tendsto _).comp
      (lim f hf)
  exact tendsto_nhds_unique ((a u v).congr' (Eventually.of_forall fun i =>
    h i e he u v x y hx hy f hf hu hv hx' hy')) ((a x y).const_mul (packetWeight j e))

include g pos unit mul strong motion in
theorem Compose.band_to_spin (hn : ‖n‖ = 1) (h : wholeBounds s P M d)
    (law : bandLaw s T n j X)
    (lim : ∀ f, 0 < f → Tendsto (fun i => cutAt s f (P i)) atTop (𝓝 (X f))) :
    spinWeight T n j (limitPoint m h) := by
  intro e he u v x y hx hy
  obtain ⟨bands,U,hU⟩ := boost_core g pos T unit mul strong motion hn he.1
  have ratio : 0 < e+1/e := by have := he.1; positivity
  have eqU : U u = x := Subtype.ext ((hU u).symm.trans hx)
  have eqV : U v = y := Subtype.ext ((hU v).symm.trans hy)
  rw [← eqU,← eqV]
  let B := wordTable m h
  refine tendsto_nhds_unique (((weight_limit (d+3) s u).inner (𝕜:=ℂ)
    ((B.continuous.tendsto _).comp (weight_limit (d+3) s v)))) ?_
  refine ((((image_weight bands ratio hU (d+3) u).inner (𝕜:=ℂ)
    ((B.continuous.tendsto _).comp (image_weight bands ratio hU (d+3) v))).const_mul
      (packetWeight j e)).congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with i hi
  have hp : 0 < (i:ℝ) := by exact_mod_cast hi
  let f := max (i:ℝ) ((e+1/e)*i)
  have hf : 0 < f := hp.trans_le (le_max_left _ _)
  have small (z : D) : s.P i (s.trunc i z) = (s.trunc i z:H) := by
    rw [s.trunc_cut hi]
    exact s.cut.core_fixed hp.le z
  have big (z : D) : s.P f (s.trunc i z) = (s.trunc i z:H) := by
    exact (congrArg (s.P f) (small z).symm).trans
      ((s.nest hp.le (le_max_left _ _) _).trans (small z))
  have image (z : D) : s.P f (U (s.trunc i z)) = (U (s.trunc i z):H) := by
    rw [← hU]
    have q := bands i hp (s.trunc i z) (small z)
    exact (congrArg (s.P f) q.symm).trans
      ((s.nest (mul_pos ratio hp).le (le_max_right _ _) _).trans q)
  have a := law e he _ _ _ _ (hU (s.trunc i u)) (hU (s.trunc i v))
    f hf (big u) (big v) (image u) (image v)
  rw [tendsto_nhds_unique (lim f hf) (limit_point_block m h hf),
    Point.matrix _ hf,Point.matrix _ hf,
    show s.cut.core hf.le (s.trunc i u) = s.trunc i u from Subtype.ext (big u),
    show s.cut.core hf.le (s.trunc i v) = s.trunc i v from Subtype.ext (big v),
    show s.cut.core hf.le (U (s.trunc i u)) = U (s.trunc i u) from Subtype.ext (image u),
    show s.cut.core hf.le (U (s.trunc i v)) = U (s.trunc i v) from Subtype.ext (image v)] at a
  exact a.symm

theorem Compose.spin_to_word (m : Motion s) (h : wholeBounds s P M d)
    (wt : spinWeight T n j (limitPoint m h)) : wordBoost T n j P := by
  intro e he u v x y hx hy
  have a := (word_form_limit m h u v).sub
    ((word_form_limit m h x y).const_mul (packetWeight j e))
  rw [wt e he u v x y hx hy,sub_self] at a
  exact a

#print axioms XuGap.Compose.local_band_law
#print axioms XuGap.Compose.band_law_limit
#print axioms XuGap.Compose.band_to_spin
#print axioms XuGap.Compose.spin_to_word
end XuGap
