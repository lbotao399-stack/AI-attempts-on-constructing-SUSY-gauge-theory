import SectorGap.RayBox
import SectorGap.RayBand
import SectorGap.RayOrigin

/-!
# One scalar matrix entry supplies the anomaly probe

First fix two ordered bumps in a small rectangular neighbourhood.
The same bumps work for every later radius. The scalar labels are
rotated in the physical quotient of the selected mixture.
-/

noncomputable section
open scoped Topology
open Filter MeasureTheory GoT LatticeGap

namespace SectorGap.AxisTest

open Profiles LatticeDag.FieldNodes

variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture}

theorem bump (turn : Turn) (p : PointClauses S G o) (B : Built S G o M)
    (tr : TranslationClause G) (rot : RotationClauses G o)
    (V W : Label) (scalar : ∀ g j, M.T.rot g (M.read (![V,W] j)) = M.read (![V,W] j))
    {b : ℂ} (hb : b ≠ 0) (lim : Tendsto
      (fun d => Point.weight d 0 1 * G 2 (Point.axis 0 d) ![V,W]) (𝓝[>] 0) (𝓝 b)) :
    ∃ f g, TimeOrdered ![f,g] ∧ Probe.Slow (Probe.pair S V W f g) := by
  obtain ⟨N,e⟩ := uniform (Z := fun d => G 2 (Point.axis 0 d) ![V,W]) hb lim
  obtain ⟨j,ord,nearby⟩ := (ordered.and (narrow e)).exists
  refine ⟨startTest j,endTest j,ord,slow hb ?_⟩
  filter_upwards [eventually_ge_atTop N] with m hm
  rw [scaled_integral p V W ord]
  refine close_integral (fun y hy => cont p _ _ (nearby y hy).1) ?_
  intro y hy
  obtain ⟨pos,h⟩ := nearby y hy
  have t : 0 < length (Probe.radius m • y) := by
    rw [length_smul (Probe.positive m)]
    exact mul_pos (Probe.positive m) pos
  rw [magnify,radial turn B tr rot _ scalar t,length_smul (Probe.positive m)]
  exact h m hm

theorem Trace.scalar {V : Fin 6 → Label} {L : Six} (h : Trace G V L) (turn : Turn)
    (p : PointClauses S G o) (B : Built S G o M)
    (tr : TranslationClause G) (rot : RotationClauses G o)
    {n : Names} (nm : HasNames n M)
    (left : V 0 = n.φ) (right : V 1 = n.φb)
    (scalar : ∀ g, M.T.rot g M.T.φ = M.T.φ ∧ M.T.rot g M.T.φb = M.T.φb)
    (nz : L 0 1 ≠ 0) :
    ∃ f g, TimeOrdered ![f,g] ∧ Probe.Slow (Probe.pair S n.φ n.φb f g) := by
  refine bump turn p B tr rot n.φ n.φb ?_ nz ?_
  · intro g j
    fin_cases j
    · change M.T.rot g (M.read n.φ) = M.read n.φ
      rw [nm.φ]
      exact (scalar _).1
    · change M.T.rot g (M.read n.φb) = M.read n.φb
      rw [nm.φb]
      exact (scalar _).2
  · simpa only [kernel,left,right] using h 0 1

end SectorGap.AxisTest

#print axioms SectorGap.AxisTest.bump
#print axioms SectorGap.AxisTest.Trace.scalar
