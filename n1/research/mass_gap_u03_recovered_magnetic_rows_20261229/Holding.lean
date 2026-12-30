import Recovered.Cross

/-! Preclude escape using a single suitable positive test on just one finer filter. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory Filter Topology
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {S : MagneticScales} {L : Micro S} {F : Boxes S} {I : ℕ → ℕ}
variable {f g : MagCoord → ℝ} {h w : C(PairBox,ℝ)} {k l : ℕ}
variable {R : ℕ → ℝ} {z₀ : SectorLimits F I}
variable {P : ∀ k, 0 < R k} (Z : ShellSelection P z₀)
open Metric
open scoped Classical
variable {D : Filter (ℕ × ℕ)} {x y z : MagCoord × MagCoord}
variable {m : ℕ} {p : PatchChoice}
open XuGap.MagneticFock947
open Finset
variable (A B : PositivePair)


structure Holding (z₀ : SectorLimits F I) where
  along : Filter (ℕ × ℕ)
  live : along.NeBot
  fine : along ≤ inOrder
  motion : translations z₀ along
  one : PositivePair
  useful : 0 < one.mass S
  roof : ℝ
  bound : ∀ᶠ t in along, one.read (z₀.stage t) ≤ roof

variable (H : Holding z₀)

theorem actual (A : PositivePair) (t : ℕ × ℕ) (z₀ : SectorLimits F I) :
    (normalizedMass (z₀.stage t) A.f A.g).re = A.read (z₀.stage t) := by
  rw [normalized_mass _ (show Even (z₀.stage t).side from fixed_even _ _ _)]
  rfl

include H in
theorem one_suffices (Z : ShellSelection P z₀) : Z.stays := by
  letI := H.live
  apply (Z.criterion zero_lt_one).mp
  intro x y δ _ _ _ i e
  obtain ⟨b,l⟩ := compare_cap (tiny i) H.one H.motion H.useful H.bound
  obtain ⟨u,v,q⟩ := (l.and ((e.mono_left H.fine).eventually (eventually_gt_atTop b))).exists
  change b < (normalizedMass (z₀.stage u) (tiny i).f (tiny i).g).re at q
  rw [actual] at q
  exact not_lt_of_ge v q

def PositivePair.limit (A : PositivePair) (Z : ShellSelection P z₀) :=
  ∫ x, pairedTest A.cf A.cg x ∂Z.exterior

theorem PositivePair.arrive (j : Z.stays) :
    Tendsto (fun t => A.read (z₀.stage t)) inOrder (𝓝 (A.limit Z)) := by
  have u := (Complex.continuous_re.tendsto _).comp (Z.pair_limit j A.cf A.cg A.sep)
  exact u.congr fun t => actual A t z₀

#print axioms XuGap.MagneticGrid.Recovered.Holding
#print axioms XuGap.MagneticGrid.Recovered.actual
#print axioms XuGap.MagneticGrid.Recovered.one_suffices
#print axioms XuGap.MagneticGrid.Recovered.PositivePair.limit
#print axioms XuGap.MagneticGrid.Recovered.PositivePair.arrive

end XuGap.MagneticGrid.Recovered
end
