import FermionDraw
import FermionNoise
import MeshOrder

/-!
# The final conditional gauge law for each exact marked and empty matrix element
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1200000
variable {ι κ τ : Type} {H K V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

open XuGap.ActualFiniteSU2OverlapU01 (Config Site SU2 Slot linkMeasure)
open Filter Topology MeasureTheory
variable {n m k : ℕ} [NeZero n] [NeZero m] [NeZero k]
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance

attribute [local instance] Choices.finite

variable {t : PrimaryHistory} {σ : HistoryScale} (z : Schedule t σ) (h : TaylorHistory t σ)
variable {S : MagneticScales} {b : Micro S}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩

theorem Schedule.through_column (first : t.side 0 = b.side) (side : t.side t.depth = S.n)
    (x : Density b.side) (c : Column b)
    (eq : ∀ U, x.read U = Real.exp (-b.u) * c.density U) :
    (z.result h first side x).read = atTerminal (z.bonds.through first side) c := by
  rw [z.read,funext eq,chain_out_scale]
  rfl

theorem Schedule.through_vacuum (first : t.side 0 = b.side) (side : t.side t.depth = S.n) :
    (z.result h first side (vacuum b)).read = atTerminal (z.bonds.through first side) b.vac :=
  z.through_column h _ _ _ _ (vacuum_read b)

theorem Schedule.through_mesh (first : t.side 0 = b.side) (side : t.side t.depth = S.n)
    (a : 2 < m) (i j : FlatSite m) :
    (z.result h first side (mesh b i j)).read =
      atTerminal (z.bonds.through first side) (b.meshColumn a i j) :=
  z.through_column h _ _ _ _ (mesh_read b a i j)

variable (first : t.side 0 = n)

omit [NeZero n] in
theorem Schedule.end_step (l : ℕ) (hl : l ≤ t.depth) (positive : 0 < l) :
    ∃ r : ℕ, ∃ P : Choices r (t.side l), ∃ T : Chain n r, ∃ y : ℝ, ∃ hy : 0 ≤ y,
      (∃ i : ℕ, ∃ hi : i < t.depth, i+1 = l ∧ y = (z.draw i hi).y) ∧
      z.bonds.chain first l hl = T.step (P.bond hy) := by
  cases l with
  | zero => exact (lt_irrefl _ positive).elim
  | succ i =>
    let d := z.draw i hl
    refine ⟨t.side i,d.P,z.bonds.chain first i (Nat.le_of_succ_le hl),d.y,d.hy,⟨i,hl,rfl,rfl⟩,?_⟩
    rw [HistoryBonds.chain]
    rfl

def Schedule.endsBelow (z : Schedule t σ) (y : ℝ) :=
  ∀ i, ∀ hi : i < t.depth, i+1 = t.depth → (z.draw i hi).y ≤ y

omit [NeZero n] [NeZero m] in
theorem Schedule.final_step (side : t.side t.depth = m) {y : ℝ}
    (positive : 0 < t.depth) (cap : z.endsBelow y) :
    ∃ r : ℕ, ∃ P : Choices r m, ∃ T : Chain n r, ∃ x : ℝ, ∃ hx : 0 ≤ x,
      x ≤ y ∧ z.bonds.through first side = T.step (P.bond hx) := by
  subst m
  obtain ⟨r,P,T,x,hx,⟨i,hi,eq,rfl⟩,e⟩ := z.end_step first t.depth le_rfl positive
  exact ⟨r,P,T,_,hx,cap i hi eq,e⟩


end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.Schedule.through_column
#print axioms XuGap.MagneticGrid.Centered.Schedule.through_vacuum
#print axioms XuGap.MagneticGrid.Centered.Schedule.through_mesh
#print axioms XuGap.MagneticGrid.Centered.Schedule.end_step
#print axioms XuGap.MagneticGrid.Centered.Schedule.final_step

/-!
# At any one field in the admissible ball the comparison returns to the physical pair
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1200000
variable {ι κ τ : Type} {H K V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

open XuGap.ActualFiniteSU2OverlapU01 (Config Site Slot linkMeasure)
open Filter Topology MeasureTheory Submodule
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

variable {h : TaylorHistory t σ} {side : t.side t.depth = S.n} {Z : Chain b.side S.n}


theorem floor_antitone (S : MagneticScales) (m : ℕ) {y z : ℝ} (h : y ≤ z) :
    singleFloor S m z ≤ singleFloor S m y := by
  unfold singleFloor fraction
  gcongr

variable {y : ℝ}

def onePoint (v : Chosen p S σ.provider.ceiling σ.provider.a r J R e)
    (a : 2 < m) (i j : FlatSite m) (b : Micro S) (y : ℝ) : Prop :=
  ∃ (t : PrimaryHistory) (h : TaylorHistory t σ) (z : Schedule t σ)
    (side : t.side t.depth = S.n) (L : σ.L = b.L) (N : t.depth = b.N),
    z.endsBelow y ∧
    let first := h.finest b side L N
    ∃ U : Config S.n, ∃ q : U ∈ patch (center v.terminal) ((S.n:ℝ)⁻¹^4),
      commonChart h side v a i j q
        ((z.result h first side (vacuum b)).v U)
        ((z.result h first side (mesh b i j)).v U)

theorem onePoint.bound (g : StableMesh (σ:=σ) v a i j)
    (o : onePoint (σ:=σ) v a i j b y) (good : 0 < b.vac.integral) (parity : Even b.side) :
    singleFloor S m y ≤ (b.meshReading i j).re ∧ (b.meshReading i j).im = 0 := by
  obtain ⟨t,h,z,side,L,N,cap,U,q,c⟩ := o
  let first := h.finest b side L N
  have u := congrFun (z.through_vacuum h first side) U
  have d := congrFun (z.through_mesh h first side a i j) U
  obtain ⟨n,P,T,x,hx,le,end₀⟩ := z.final_step first side (N.symm ▸ b.depth) cap
  rw [end₀] at u d
  have r := held_paid hx P T g c u d good parity
  exact ⟨(floor_antitone S m le).trans r.1,r.2⟩

theorem onePoint.of_series {z : Schedule t σ} {q : U ∈ patch (center v.terminal) ((S.n:ℝ)⁻¹^4)}
    {L : List Stencil} {k l : ℕ} {u w : Fields S.n} {Z : Increments S.n}
    (g : StableMesh (σ:=σ) v a i j) (ratio : σ.L = b.L) (N : t.depth = b.N)
    (cap : z.endsBelow y) (norm : normalizedTest L) (path : shortList L S.x R)
    (mass : stencilMass L ≤ J)
    (T : Reading (v.band q k (t.connected h.estimates side)) l) (o : Ordered T)
    (pair₀ : PairedRead (v.band q k (t.connected h.estimates side)).F u w)
    (c : NormalTerms (v.band q k (t.connected h.estimates side)) p.D p.s L
      (sampleBox S.n (meshBox a i)) (sampleBox S.n (meshBox a j)) Z e)
    (x : ℝ)
    (u₀ : Tendsto (fun k => (Real.exp x:ℂ) • unmarked Z T u w k) atTop
      (𝓝 ((z.result h (h.finest b side ratio N) side (vacuum b)).v U)))
    (u₂ : Tendsto (fun k => (↑(Real.exp x * S.weight):ℂ) • marked Z T u w k) atTop
      (𝓝 ((z.result h (h.finest b side ratio N) side (mesh b i j)).v U))) :
    onePoint (σ:=σ) v a i j b y :=
  ⟨t,h,z,side,ratio,N,cap,U,q,from_series g h side k norm path mass T o pair₀ c x _ _ u₀ u₂⟩

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.floor_antitone
#print axioms XuGap.MagneticGrid.Centered.onePoint.bound
#print axioms XuGap.MagneticGrid.Centered.onePoint.of_series

/-!
# One physical pair along the selected cutoff and period filters
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1200000
variable {ι κ τ : Type} {H K V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

open XuGap.ActualFiniteSU2OverlapU01 (Config Site Slot linkMeasure)
open Filter Topology MeasureTheory Submodule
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

variable {h : TaylorHistory t σ} {side : t.side t.depth = S.n} {Z : Chain b.side S.n}


variable {G E F Y I J₀ α : Type*} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [AddCommGroup Y] [Module ℂ Y] {l : Filter α}
    {P : Separated I E} {Q : Separated J₀ F}
    {M : MovingProbes P l} {N : MovingProbes Q l}
    {R₀ : NeutralRing G E F Y} {m₀ : E →ₗ[ℂ] ℂ}

variable {T : OrbitIdentity R₀ Q m₀} {A : TestRows M} {B : TestRows N}
variable {ξ : ℂ}

theorem onePoint.original [l.NeBot] {y : ℝ} (Y : Boxes S) {u φ : ℕ → ℕ}
    (g : StableMesh (σ:=σ) v a i j) (large : StrictMono u) (fine : StrictMono φ)
    (d : localTest T A B (Y.meshStage u φ) inOrder i j ξ)
    (f : ∃ᶠ t in inOrder, onePoint (σ:=σ) v a i j (Y.meshStage u φ t) y) :
    Tendsto (fun t => (Y.meshStage u φ t).spacing) inOrder (𝓝 0) ∧
    Tendsto (fun t : ℕ × ℕ => (3:ℝ)^(u t.1)) inOrder atTop ∧
    Tendsto (fun t => normalizedMass (Y.meshStage u φ t)
      (meshCell m (meshPoint i)) (meshCell m (meshPoint j))) inOrder
      (𝓝 (ξ * (↑(profileMass S (meshCell m (meshPoint i)) *
        profileMass S (meshCell m (meshPoint j))):ℂ))) ∧
    0 < singleFloor S m y ∧ singleFloor S m y ≤ ξ.re ∧ ξ.im = 0 ∧ ξ ≠ 0 := by
  obtain ⟨_,c,h⟩ := ordered_mesh Y large fine
  obtain ⟨k,hk,L,hL⟩ := fixed_time p Y
  have j₀ : ∃ᶠ t in inOrder, singleFloor S m y ≤ ((Y.meshStage u φ t).meshReading i j).re ∧
      ((Y.meshStage u φ t).meshReading i j).im = 0 := by
    refine (f.and_eventually ((mesh_cutoff fine).eventually (eventually_ge_atTop L))).mono ?_
    intro t u₀
    exact u₀.1.bound g (raw_sector_margins hk (hL _ _ u₀.2)).1 (fixed_even Y _ _)
  have w₀ := ge_of_tendsto_of_frequently ((Complex.continuous_re.tendsto _).comp d.limit)
    (j₀.mono fun _ h => h.1)
  have r₀ := tendsto_nhds_unique_of_frequently_eq
    ((Complex.continuous_im.tendsto _).comp d.limit) tendsto_const_nhds (j₀.mono fun _ h => h.2)
  have positive := single_positive S m y
  have ne : ξ ≠ 0 := by
    intro hx
    exact not_le.mpr positive (by simpa only [hx,Complex.zero_re] using w₀)
  refine ⟨c,h,?_,positive,w₀,r₀,ne⟩
  rw [mesh_physical_units S a i j]
  exact (d.limit.mul_const ((cellVolume S m ^ 2 : ℝ):ℂ)).congr'
    (Eventually.of_forall fun t => (Y.meshStage u φ t).mesh_cancel i j)

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.onePoint.original
