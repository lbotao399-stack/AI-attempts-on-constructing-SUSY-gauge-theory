import Recovered.Holding

/-! The scalar is fixed by the original winding reading, in physical units. -/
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

variable (H : Holding z₀)


include H in
theorem push_to_limit : A.limit Z * B.mass S ≤ B.limit Z * A.mass S := by
  letI := H.live
  have j := one_suffices H Z
  have x := (A.arrive Z j).mono_left H.fine
  have y := (B.arrive Z j).mono_left H.fine
  apply le_of_tendsto_of_tendsto (tendsto_const_nhds.mul (B.price S false))
    (tendsto_const_nhds.mul (A.price S true))
  filter_upwards [differences A B H.motion] with m e
  exact sub_nonpos.mp (le_of_tendsto_of_tendsto
    ((x.mul_const (B.volume S false m)).sub (y.mul_const (A.volume S true m))) e
      (Eventually.of_forall fun _ => bracket A B _ _))

include H in
theorem product_law : A.limit Z * B.mass S = B.limit Z * A.mass S :=
  le_antisymm (push_to_limit Z A B H) (push_to_limit Z B A H)

def amplitude (Z : ShellSelection P z₀) (p : PatchChoice) := signal p Z / profiles S (3^p.j)

include H in
theorem identified (p : PatchChoice) :
    A.limit Z = amplitude Z p * A.mass S := by
  have r := product_law Z A (wind p) H
  have c : (wind p).mass S = profiles S (3^p.j) := winding_mass _ _
  rw [c] at r
  rw [amplitude,div_mul_eq_mul_div,eq_div_iff (profiles_positive S (by positivity : 0 < 3^p.j)).ne']
  exact r

include H in
theorem fixed_positive (p : PatchChoice) :
    Tendsto (fun t => normalizedMass (z₀.stage t) A.f A.g) inOrder
      (𝓝 ((amplitude Z p * (profileMass S A.f * profileMass S A.g):ℝ):ℂ)) := by
  change Tendsto _ _ (𝓝 ((amplitude Z p * A.mass S:ℝ):ℂ))
  rw [←identified Z A H p]
  exact Z.pair_limit (one_suffices H Z) A.cf A.cg A.sep

#print axioms XuGap.MagneticGrid.Recovered.push_to_limit
#print axioms XuGap.MagneticGrid.Recovered.product_law
#print axioms XuGap.MagneticGrid.Recovered.amplitude
#print axioms XuGap.MagneticGrid.Recovered.identified
#print axioms XuGap.MagneticGrid.Recovered.fixed_positive

end XuGap.MagneticGrid.Recovered
end
