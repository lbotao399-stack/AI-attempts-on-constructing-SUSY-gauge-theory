import LocalBounds.TimeLine
import LocalBounds.TimeMargin

/-!
# Physical separated fields at all eight pairs of positions

The four labels are the centered scalar, a, e and b in that order.
Only the polynomial order and constant are enlarged, uniformly over
the four labels. The domain, energy pieces and actual time smears are
unchanged.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose
open Continuum
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    (g : Generators m) (pos : ∀ x : D, 0 ≤ (⟪x,s.energy x⟫_ℂ).re)
    (A : Point s) (f : TimeTest)
local notation "OpH" => H →L[ℂ] H
variable {S Λ : Type*} [AddCommGroup S] [Module ℝ S]
    {t : Tests S} (F : PointFamily m Λ) {w : Momentum}
    (loc : F.Local g pos t) (j : ℕ) (ℓ : Fin 4 → Λ)
    (hw : w 0 = 0) (hu : ‖w‖ = 1)

def Compose.siteTag (i : Fin 8) (b : Bool) : Fin 4 :=
  if b then ![0,3,1,2,0,1,0,2] i else ![3,0,2,1,1,0,2,0] i

def Compose.siteOrder := ∑ i, (F.point (ℓ i)).order
def Compose.siteCost := ∑ i, Chart.cost (F.point (ℓ i))

theorem Compose.site_order (i : Fin 4) : (F.point (ℓ i)).order ≤ siteOrder F ℓ :=
  Finset.single_le_sum (fun k _ => Nat.zero_le (F.point (ℓ k)).order) (Finset.mem_univ i)

theorem Compose.site_cost (i : Fin 4) : Chart.cost (F.point (ℓ i)) ≤ siteCost F ℓ :=
  Finset.single_le_sum (fun k _ => Chart.cost_nonneg (F.point (ℓ k))) (Finset.mem_univ i)

def Compose.relaxTime {n N : ℕ} {c C : ℝ} (T : TimeField s.pieces n c)
    (hn : n ≤ N) (hc : c ≤ C) : TimeField s.pieces N C where
  nonneg := T.nonneg.trans hc
  smear := T.smear
  flow := T.flow
  unit := T.unit
  block := T.block
  cont := T.cont
  point a b t := (T.point a b t).trans
    (mul_le_mul hc (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) a,Nat.cast_nonneg (α:=ℝ) b]) hn)
      (by positivity) (T.nonneg.trans hc))
  derivative := T.derivative
  resolve := T.resolve

def Compose.timeFamily (a : Spread) : SeparatedFields Bool s.pieces
    (siteOrder F ℓ) (siteCost F ℓ) outerTime where
  field i := relaxTime (Temporal.atPoint g pos (F.point (ℓ (siteTag a.1 i)))
    (sitePosition w a.2 i)) (site_order F ℓ _) (site_cost F ℓ _)
  odd i := F.parity (ℓ (siteTag a.1 i))
  spectral i := Temporal.atPoint_spectral g pos (F.point (ℓ (siteTag a.1 i))) (sitePosition w a.2 i)
  commute i k hik p q hp hq := time_line_local g pos t F loc
    (diamond_open _ _) (diamond_open _ _) (site_separation hw hu a.2.property hik)
    (ℓ (siteTag a.1 i)) (ℓ (siteTag a.1 k)) _ _ p q
    (outer_time_inside _ hp) (outer_time_inside _ hq)

def Compose.averagedFamily (a : Spread) (j : ℕ) : SeparatedFields Bool s.pieces
    (siteOrder F ℓ) (siteCost F ℓ) outerTime where
  field i := relaxTime (Temporal.atPoint g pos
    (timePoint g pos (F.point (ℓ (siteTag a.1 i))) _ (site_mass j))
    (sitePosition w a.2 i)) (site_order F ℓ _) (site_cost F ℓ _)
  odd i := F.parity (ℓ (siteTag a.1 i))
  spectral i := Temporal.atPoint_spectral g pos
    (timePoint g pos (F.point (ℓ (siteTag a.1 i))) _ (site_mass j)) (sitePosition w a.2 i)
  commute i k hik p q hp hq := time_pair_commute g pos
    (F.point (ℓ (siteTag a.1 i))) _ (F.point (ℓ (siteTag a.1 k))) _ (site_mass j)
    (site_mass j) (sitePosition w a.2 i) (sitePosition w a.2 k) p q
    (F.parity (ℓ (siteTag a.1 i))) (F.parity (ℓ (siteTag a.1 k))) fun u hpu v hqv =>
      time_line_local g pos t F loc (diamond_open _ _) (diamond_open _ _)
        (site_separation hw hu a.2.property hik) _ _ _ _ _ _
        (double_time_inside _ j hp u hpu) (double_time_inside _ j hq v hqv)

theorem Compose.family_average (a : Spread) (j : ℕ) (i : Bool) :
    TimeAverageOf ((averagedFamily g pos F loc ℓ hw hu a j).field i)
      ((timeFamily g pos F loc ℓ hw hu a).field i) (siteTest j) := by
  have h := dyadic_average g pos (F.point (ℓ (siteTag a.1 i))) (sitePosition w a.2 i) innerTime j
  exact ⟨h.mass,h.flow,h.translate⟩

#print axioms XuGap.Compose.site_order
#print axioms XuGap.Compose.site_cost
#print axioms XuGap.Compose.family_average
end XuGap
