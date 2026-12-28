import LocalBounds.TimeFamilies
import LocalBounds.InwardMargin
/-!
# Uniform families above an arbitrary dyadic separation floor

Both the raw and averaged fields come from the same point family.
The fields, energy pieces and polynomial order are unchanged. Only
the spacelike margin and the starting index depend on the floor.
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

abbrev Compose.InwardSpread (n : ℕ) := Fin 8 × Ici (rayFloor n)

variable (n : ℕ)

def Compose.inwardFamily (a : InwardSpread n) : SeparatedFields Bool s.pieces
    (siteOrder F ℓ) (siteCost F ℓ) (smallTime outerTime n) where
  field i := relaxTime (Temporal.atPoint g pos (F.point (ℓ (siteTag a.1 i)))
    (sitePosition w a.2 i)) (site_order F ℓ _) (site_cost F ℓ _)
  odd i := F.parity (ℓ (siteTag a.1 i))
  spectral i := Temporal.atPoint_spectral g pos (F.point (ℓ (siteTag a.1 i))) (sitePosition w a.2 i)
  commute i k hik p q hp hq := time_line_local g pos t F loc
    (diamond_open _ _) (diamond_open _ _) (inward_separation n hw hu a.2.property hik)
    (ℓ (siteTag a.1 i)) (ℓ (siteTag a.1 k)) _ _ p q
    (inward_outer n _ hp) (inward_outer n _ hq)

def Compose.inwardAverage (a : InwardSpread n) (j : ℕ) : SeparatedFields Bool s.pieces
    (siteOrder F ℓ) (siteCost F ℓ) (smallTime outerTime n) where
  field i := relaxTime (Temporal.atPoint g pos
    (timePoint g pos (F.point (ℓ (siteTag a.1 i))) _ (site_mass (n+j)))
    (sitePosition w a.2 i)) (site_order F ℓ _) (site_cost F ℓ _)
  odd i := F.parity (ℓ (siteTag a.1 i))
  spectral i := Temporal.atPoint_spectral g pos
    (timePoint g pos (F.point (ℓ (siteTag a.1 i))) _ (site_mass (n+j))) (sitePosition w a.2 i)
  commute i k hik p q hp hq := time_pair_commute g pos
    (F.point (ℓ (siteTag a.1 i))) _ (F.point (ℓ (siteTag a.1 k))) _ (site_mass (n+j))
    (site_mass (n+j)) (sitePosition w a.2 i) (sitePosition w a.2 k) p q
    (F.parity (ℓ (siteTag a.1 i))) (F.parity (ℓ (siteTag a.1 k))) fun u hpu v hqv =>
      time_line_local g pos t F loc (diamond_open _ _) (diamond_open _ _)
        (inward_separation n hw hu a.2.property hik) _ _ _ _ _ _
        (inward_double n _ j hp u hpu) (inward_double n _ j hq v hqv)

theorem Compose.inward_average (a : InwardSpread n) (j : ℕ) (i : Bool) :
    TimeAverageOf ((inwardAverage g pos F loc ℓ hw hu n a j).field i)
      ((inwardFamily g pos F loc ℓ hw hu n a).field i) (timeDilate (timeBump (smallTime innerTime n)) (2^j)) := by
  rw [small_shift]
  have h := dyadic_average g pos (F.point (ℓ (siteTag a.1 i))) (sitePosition w a.2 i) innerTime (n+j)
  exact ⟨h.mass,h.flow,h.translate⟩

#print axioms XuGap.Compose.inward_average
end XuGap
