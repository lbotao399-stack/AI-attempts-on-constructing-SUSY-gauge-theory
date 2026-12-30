import Recovered.Near

/-! The two bounding partitions and their physical masses. -/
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


def PositivePair.first (A : PositivePair) := (sampler_exists A.cf).some
def PositivePair.last (A : PositivePair) := (sampler_exists A.cg).some
def PositivePair.mass (A : PositivePair) (S : MagneticScales) :=
  profileMass S A.f * profileMass S A.g
def PositivePair.read (A : PositivePair) (L : Micro S) := testPair L A.f A.g
def PositivePair.volume (A : PositivePair) (S : MagneticScales) :=
  sampledMass S A.first A.last
def PositivePair.cut (A : PositivePair) (b : Bool) (m : ℕ) (L : Micro S) :=
  sampledTest A.first A.last b m L

theorem PositivePair.nonneg (L : Micro S) : 0 ≤ A.read L := test_positive L A.nf A.ng
theorem PositivePair.lower (m : ℕ) (L : Micro S) :
    A.cut false m L ≤ A.read L :=
  (sampled_bounds A.first A.last A.pf A.pg A.nf A.ng m L).1
theorem PositivePair.upper (m : ℕ) (L : Micro S) :
    A.read L ≤ A.cut true m L :=
  (sampled_bounds A.first A.last A.pf A.pg A.nf A.ng m L).2

theorem PositivePair.price (S : MagneticScales) (b : Bool) :
    Tendsto (A.volume S b) atTop (𝓝 (A.mass S)) :=
  sampled_limit A.first A.last S b A.cf A.cg A.pf A.pg

theorem PositivePair.vol_nonneg (S : MagneticScales) (b : Bool) (m : ℕ) :
    0 ≤ A.volume S b m := by
  have u : 2 < m+3 := by omega
  unfold PositivePair.volume sampledMass profileMass
  exact mul_nonneg
    (mul_nonneg (pow_nonneg S.period_pos.le _)
      (integral_nonneg (sampler_nonneg A.first b u A.nf)))
    (mul_nonneg (pow_nonneg S.period_pos.le _)
      (integral_nonneg (sampler_nonneg A.last b u A.ng)))

theorem PositivePair.centered (h : translations z₀ D) (hy : y ∈ offPeriods) :
    ∀ᶠ m in atTop, ∀ (b : Bool) (x z : FlatSite (m+3)),
      A.first.coeff b x ≠ 0 → A.last.coeff b z ≠ 0 →
      aligned z₀ D m (meshPoint x,meshPoint z) y := by
  obtain ⟨δ,g,e⟩ := buffer_exists A.sep
  have c : IsCompact (cthickening δ (nearProfile A.f ×ˢ nearProfile A.g)) :=
    ((near_compact A.f).prod (near_compact A.g)).cthickening
  filter_upwards [compact_shift h hy c e,mesh_resolution.eventually (gt_mem_nhds one_pos),
    mesh_resolution.eventually (gt_mem_nhds g)] with m hm p q
  exact fun b x z r u => hm _ (buffer_point (f:=A.f) (g:=A.g) p.le q.le x z
    (A.first.within b _ (meshPoint x)) (A.last.within b _ (meshPoint z)) r u)

#print axioms XuGap.MagneticGrid.Recovered.PositivePair.first
#print axioms XuGap.MagneticGrid.Recovered.PositivePair.last
#print axioms XuGap.MagneticGrid.Recovered.PositivePair.mass
#print axioms XuGap.MagneticGrid.Recovered.PositivePair.read
#print axioms XuGap.MagneticGrid.Recovered.PositivePair.volume
#print axioms XuGap.MagneticGrid.Recovered.PositivePair.cut
#print axioms XuGap.MagneticGrid.Recovered.PositivePair.nonneg
#print axioms XuGap.MagneticGrid.Recovered.PositivePair.lower
#print axioms XuGap.MagneticGrid.Recovered.PositivePair.upper
#print axioms XuGap.MagneticGrid.Recovered.PositivePair.price
#print axioms XuGap.MagneticGrid.Recovered.PositivePair.vol_nonneg
#print axioms XuGap.MagneticGrid.Recovered.PositivePair.centered

end XuGap.MagneticGrid.Recovered
end
