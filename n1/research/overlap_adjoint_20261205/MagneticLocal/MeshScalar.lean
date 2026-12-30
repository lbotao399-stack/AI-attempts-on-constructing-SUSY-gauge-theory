import MeshMass
import OrbitLimit
import FineStage

/-!
# One fixed pair on a recurrent set of cutoffs suffices
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators ComplexConjugate
open Filter Topology MeasureTheory Matrix Module Submodule
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Config linkMeasure Site Op)
open XuGap.MagneticMixedDerivatives947 (MagCoord)
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5000

variable {m n k : ℕ} [NeZero n] [NeZero m]
variable {σ : HistoryScale} {t : PrimaryHistory}
variable {S : MagneticScales} {p : PatchChoice} {W R J r e : ℝ}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
variable {v : Chosen p S σ.provider.ceiling σ.provider.a r J R e}
variable {w : VacuumTime S σ.provider.ceiling σ.provider.a r W}
variable {U V : Config S.n} {b : Micro S} {d : ℝ}
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {a : 2 < m} {i j : FlatSite m}

variable {G E F Y I J₀ α : Type*} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [AddCommGroup Y] [Module ℂ Y] {l : Filter α}
    {P : Separated I E} {Q : Separated J₀ F}
    {M : MovingProbes P l} {N : MovingProbes Q l}
    {R₀ : NeutralRing G E F Y} {m₀ : E →ₗ[ℂ] ℂ}

variable {ι : Type*} {s : Filter ι} {z : ι → ℂ}
variable {T : OrbitIdentity R₀ Q m₀} {A : TestRows M} {B : TestRows N}

variable {D : ι → Micro S} {ξ : ℂ}

def localTest (T : OrbitIdentity R₀ Q m₀) (A : TestRows M) (B : TestRows N)
    (D : ι → Micro S) (s : Filter ι) (i j : FlatSite m) (ξ : ℂ) :=
  Nonempty (OrbitRows T A B s (fun t => (D t).meshReading i j - ξ))

theorem localTest.limit [l.NeBot] (d : localTest T A B D s i j ξ) :
    Tendsto (fun t => (D t).meshReading i j) s (𝓝 ξ) := by
  simpa only [sub_add_cancel,zero_add] using d.some.limit.add_const ξ

theorem localTest.scalar [l.NeBot] (g : StableMesh (σ:=σ) v a i j)
    (d : localTest T A B D s i j ξ)
    (late : ∃ᶠ t in s, meshExpansion (σ:=σ) v a i j (D t) ∧ Even (D t).side ∧
      ∃ M : ℕ, 0 < M ∧ fineTime p M (D t).side) :
    0 < meshFloor S ∧ meshFloor S ≤ ξ.re ∧ ξ.im = 0 ∧ ξ ≠ 0 := by
  have k : ∃ᶠ t in s, meshFloor S ≤ ((D t).meshReading i j).re ∧
      ((D t).meshReading i j).im = 0 := by
    refine late.mono ?_
    rintro t ⟨d,e,_,h,u⟩
    exact d.paid g h u e
  have w := ge_of_tendsto_of_frequently ((Complex.continuous_re.tendsto _).comp d.limit)
    (k.mono fun _ h => h.1)
  have c := tendsto_nhds_unique_of_frequently_eq
    ((Complex.continuous_im.tendsto _).comp d.limit) tendsto_const_nhds
    (k.mono fun _ h => h.2)
  refine ⟨mesh_floor_pos S,w,c,?_⟩
  exact fun e => not_le.mpr (mesh_floor_pos S) (by simpa only [e,Complex.zero_re] using w)

theorem localTest.boxes [l.NeBot] (g : StableMesh (σ:=σ) v a i j)
    (Y : Boxes S) (u φ : ι → ℕ) (fine : Tendsto φ s atTop)
    (d : localTest T A B (fun t => Y.fixed (u t) (φ t)) s i j ξ)
    (f : ∃ᶠ t in s, meshExpansion (σ:=σ) v a i j (Y.fixed (u t) (φ t))) :
    0 < meshFloor S ∧ meshFloor S ≤ ξ.re ∧ ξ.im = 0 ∧ ξ ≠ 0 := by
  obtain ⟨k,hk,L,hL⟩ := fixed_time p Y
  apply d.scalar g
  exact (f.and_eventually (fine.eventually (eventually_ge_atTop L))).mono
    fun t z => ⟨z.1,fixed_even Y _ _,k,hk,hL _ _ z.2⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.localTest.limit
#print axioms XuGap.MagneticGrid.localTest.scalar
#print axioms XuGap.MagneticGrid.localTest.boxes
