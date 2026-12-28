import CrossLimit
import DisplacementSite

/-!
# The ordered two-site identity at positive Euclidean separation

Opposite infinitesimal translations of the two sites give the
antisymmetric terms in the first primitive and in the curl component.
There is no exchange of the two odd insertions.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient
open Continuum (PointFamily Motion Generators Sector Charges)

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z₀ : ContinuumSector J L ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {φ : V} (C : MultipletChart Z₀ F) {d e : ℝ}

def site_change (F : PointMultiplet Z₀.fields.susy V τ)
    (p : V → V → Op H) (φ : V) (u : WeylPair) (w : Momentum) :=
  p (F.motionD w (F.rayCurrent u)) φ - p φ (F.motionD w (F.rayCurrent u)) +
    (p (F.motionD w φ) (F.rayCurrent u) - p (F.rayCurrent u) (F.motionD w φ))

def site_N (F : PointMultiplet Z₀.fields.susy V τ)
    (p : V → V → Op H) (φ : V) (u : WeylPair) (w : Momentum) :=
  p (F.oneForm w (conj u)) φ - p φ (F.oneForm w (conj u))

def site_M (F : PointMultiplet Z₀.fields.susy V τ)
    (p : V → V → Op H) (φ : V) (u z : WeylPair) (B : V) (w : Momentum) :=
  p (F.movingPrimitive w u z B) φ - p φ (F.movingPrimitive w u z B) +
    (p (F.oneForm w (conj u)) (F.rayCurrent u) + p (F.rayCurrent u) (F.oneForm w (conj u)))

def cut_order (C : MultipletChart Z₀ F) (x : FourMomentum) (d e : ℝ) (v w : V) :=
  ordered_cross C v w x d e

def sep_order (C : MultipletChart Z₀ F) (x : FourMomentum) (d : ℝ) (v w : V) :=
  separated_cross C v w x d

variable {s : Sector J.resolution.smooth} {m : Motion s} {g : Generators m}
    {Λ : Type*} {P : PointFamily m Λ} (q : Charges g P.grade)
    {u z : WeylPair} {B : V}

theorem cut_displacement (same : q.physical = Z₀.fields.susy)
    (h : PointScalar F φ) (det : (conj u) 0 * z 1 - (conj u) 1 * z 0 = 1)
    (a : SpecialCurl F (conj u) z B) (w : Momentum) (x : FourMomentum)
    (hd : 0 ≤ d) (he : d ≤ e) :
    site_change F (cut_order C x d e) φ u w =
      bandTranslate (J.rayMoment d u) (site_N F (cut_order C x d e) φ u w) +
        bandAct (Z₀.spinBandBar d (conj z)) false (site_M F (cut_order C x d e) φ u z B w) := by
  have r := ray_generator J u
  have t := dotted_generator (P := P) q same z
  obtain ⟨rl,rr⟩ := r.ends hd he x
  obtain ⟨tl,tr⟩ := t.ends hd he x
  have k := hd.trans he
  have m := displaced_middle (t.borel k (euclidean_bounded x))
    (polar_commute C h k z) (r.borel k (euclidean_bounded x))
    (ray_site C h det k) (tangent_site C h det k w) (curl_site C h det a k w)
  have middle := congrArg (fun X => end_left J x d * X * end_right J x d) m
  dsimp only at middle
  rw [mul_add (end_left J x d) (bandTranslate (J.rayMoment e u) _),
    add_mul _ (end_left J x d * bandAct _ _ _),
    ← derivative_ends rl rr,← even_ends tl tr] at middle
  simp only [site_change,site_N,site_M,cut_order,cross_expansion,motion_action C k,
    mul_add,add_mul,sub_mul,mul_sub,map_add,map_sub] at middle ⊢
  rw [add_sub_assoc] at middle
  exact middle

theorem separated_displacement (same : q.physical = Z₀.fields.susy)
    (h : PointScalar F φ) (det : (conj u) 0 * z 1 - (conj u) 1 * z 0 = 1)
    (a : SpecialCurl F (conj u) z B) (w : Momentum) (x : FourMomentum)
    (hx : x.1 ≠ 0) (hd : 0 ≤ d) :
    site_change F (sep_order C x d) φ u w =
      bandTranslate (J.rayMoment d u) (site_N F (sep_order C x d) φ u w) +
        bandAct (Z₀.spinBandBar d (conj z)) false (site_M F (sep_order C x d) φ u z B w) := by
  have lim (v t : V) := cross_limit C v t x hx d
  have left : Tendsto (fun e => site_change F (cut_order C x d e) φ u w)
      atTop (𝓝 (site_change F (sep_order C x d) φ u w)) :=
    ((lim _ _).sub (lim _ _)).add ((lim _ _).sub (lim _ _))
  have n : Tendsto (fun e => site_N F (cut_order C x d e) φ u w)
      atTop (𝓝 (site_N F (sep_order C x d) φ u w)) := (lim _ _).sub (lim _ _)
  have b : Tendsto (fun e => site_M F (cut_order C x d e) φ u z B w)
      atTop (𝓝 (site_M F (sep_order C x d) φ u z B w)) :=
    ((lim _ _).sub (lim _ _)).add ((lim _ _).add (lim _ _))
  have right := ((bandTranslate (J.rayMoment d u)).continuous.continuousAt.tendsto.comp n).add
    ((bandAct (Z₀.spinBandBar d (conj z)) false).continuous.continuousAt.tendsto.comp b)
  exact tendsto_nhds_unique (left.congr' ((eventually_ge_atTop d).mono fun _ he =>
    cut_displacement (P := P) C q same h det a w x hd he)) right

#print axioms XuGap.EnergyUnits.cut_displacement
#print axioms XuGap.EnergyUnits.separated_displacement
end EnergyUnits
end XuGap
