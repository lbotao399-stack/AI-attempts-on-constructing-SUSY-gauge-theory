import LatticeDag.XiKernel
import SectorGap.TurnBumps

/-!
# Recover the ordered point values from a selection alone

The width is sent to zero last, after both lattice limits. A separate
normalized positive bump is used in each coordinate of the product.
No point operator or sector enters the definition of the reading.
-/

noncomputable section
open scoped Topology SchwartzMap
open Filter MeasureTheory Function GoT LatticeGap LatticeDag.FieldNodes

namespace SectorGap.Profiles

variable {k : ℕ}

abbrev Table := ∀ k : ℕ, (Fin k → E4) → (Fin k → Label) → ℂ

def evaluate (G : Points) : Table := fun k x V => G k x V

/-- The indicated values use only the Schwinger limits of fixed,
ordered products. Only strictly time-ordered x will be used. -/
def fromBoxes (S : Schwinger) : Table :=
  fun k x V => limUnder atTop (fun n => S k V (test n ∘ x))

variable {S : Schwinger} {G : Points} {o : Ops} {x : Fin k → E4}

theorem value (p : PointClauses S G o) (h : ∀ i j, i < j → x i 0 < x j 0) (V : Fin k → Label) :
    Tendsto (fun n => S k V (test n ∘ x)) atTop (𝓝 (G k x V)) := by
  have inj : Injective x := by
    intro i j e
    by_contra ne
    rcases lt_or_gt_of_ne ne with l | l
    · have := h i j l; rw [e] at this; exact lt_irrefl _ this
    · have := h j i l; rw [e] at this; exact lt_irrefl _ this
  have c : ∀ᶠ y in 𝓝 x, ContinuousAt (fun z => G k z V) y := by
    have u := LatticeDag.Xi.injective_open k
    filter_upwards [u.mem_nhds inj] with y hy
    exact (p.smooth k V).continuousOn.continuousAt (u.mem_nhds hy)
  refine (near c).congr' ?_
  filter_upwards [time h] with n htime
  rw [p.kernel k V _ htime]
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)

theorem fromBoxes_eq (p : PointClauses S G o) (h : ∀ i j, i < j → x i 0 < x j 0) (V : Fin k → Label) :
    fromBoxes S k x V = G k x V :=
  (value p h V).limUnder_eq

end SectorGap.Profiles

#print axioms SectorGap.Profiles.value
#print axioms SectorGap.Profiles.fromBoxes_eq
