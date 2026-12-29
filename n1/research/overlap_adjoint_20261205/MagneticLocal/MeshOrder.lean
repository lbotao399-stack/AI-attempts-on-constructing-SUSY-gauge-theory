import MeshScalar
import RawOrder

/-!
# Cutoff before period and recovery of the original undivided normalization
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators ComplexConjugate
open Filter Topology MeasureTheory Matrix Module Submodule
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Config linkMeasure Site Op)
open XuGap.MagneticMixedDerivatives947 (MagCoord)
set_option maxHeartbeats 2500000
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

variable {T : OrbitIdentity R₀ Q m₀} {A : TestRows M} {B : TestRows N}
variable {ξ : ℂ}

def Boxes.meshStage (Y : Boxes S) (u φ : ℕ → ℕ) (t : ℕ × ℕ) :=
  Y.fixed (u t.1) (φ t.2)

theorem mesh_cutoff {φ : ℕ → ℕ} (fine : StrictMono φ) :
    Tendsto (fun t : ℕ × ℕ => φ t.2) inOrder atTop :=
  fun _ a => Filter.mem_curry_iff.mpr (Eventually.of_forall fun _ => fine.tendsto_atTop a)

theorem ordered_mesh (Y : Boxes S) {u φ : ℕ → ℕ} (large : StrictMono u) (fine : StrictMono φ) :
    (∀ t : ℕ × ℕ, (Y.meshStage u φ t).spacing = (Y.physical (u t.1) (φ t.2)).spacing ∧
      (Y.meshStage u φ t).β = (Y.physical (u t.1) (φ t.2)).beta ∧
      (Y.meshStage u φ t).u/(S.n:ℝ)^4 = Y.u (u t.1) (φ t.2)/(Y.terminal (u t.1):ℝ)^4) ∧
    Tendsto (fun t => (Y.meshStage u φ t).spacing) inOrder (𝓝 0) ∧
    Tendsto (fun t : ℕ × ℕ => (3:ℝ)^(u t.1)) inOrder atTop := by
  refine ⟨fun t => ⟨rfl,rfl,common_density Y _ _⟩,
    through_order (fun i => (common_cutoff Y (u i)).1.comp fine.tendsto_atTop)
      tendsto_const_nhds,?_⟩
  have h := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 3)).comp large.tendsto_atTop
  exact fun _ a => Filter.mem_curry_iff.mpr ((h.eventually a).mono fun _ b =>
    Eventually.of_forall fun _ => b)

theorem Micro.mesh_cancel (b : Micro S) (i j : FlatSite m) :
    b.meshReading i j * ((cellVolume S m ^ 2 : ℝ) : ℂ) =
      normalizedMass b (meshCell m (meshPoint i)) (meshCell m (meshPoint j)) := by
  rw [Micro.meshReading,div_mul_cancel₀]
  exact Complex.ofReal_ne_zero.mpr (pow_pos (cell_mass_pos S m) 2).ne'

theorem localTest.original [l.NeBot] (Y : Boxes S) {u φ : ℕ → ℕ}
    (g : StableMesh (σ:=σ) v a i j) (large : StrictMono u) (fine : StrictMono φ)
    (d : localTest T A B (Y.meshStage u φ) inOrder i j ξ)
    (f : ∃ᶠ t in inOrder, meshExpansion (σ:=σ) v a i j (Y.meshStage u φ t)) :
    Tendsto (fun t => (Y.meshStage u φ t).spacing) inOrder (𝓝 0) ∧
    Tendsto (fun t : ℕ × ℕ => (3:ℝ)^(u t.1)) inOrder atTop ∧
    Tendsto (fun t => normalizedMass (Y.meshStage u φ t)
      (meshCell m (meshPoint i)) (meshCell m (meshPoint j))) inOrder
      (𝓝 (ξ * (↑(profileMass S (meshCell m (meshPoint i)) *
        profileMass S (meshCell m (meshPoint j))):ℂ))) ∧
    0 < meshFloor S ∧ meshFloor S ≤ ξ.re ∧ ξ.im = 0 ∧ ξ ≠ 0 := by
  obtain ⟨_,c,h⟩ := ordered_mesh Y large fine
  have v₀ := localTest.boxes (s:=inOrder) (a:=a) (T:=T) (A:=A) (B:=B) (i:=i) (j:=j)
    (ξ:=ξ) g Y (fun t : ℕ × ℕ => u t.1) (fun t => φ t.2) (mesh_cutoff fine) d f
  refine ⟨c,h,?_,v₀⟩
  rw [mesh_physical_units S a i j]
  exact (d.limit.mul_const ((cellVolume S m ^ 2 : ℝ):ℂ)).congr'
    (Eventually.of_forall fun t => (Y.meshStage u φ t).mesh_cancel i j)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.mesh_cutoff
#print axioms XuGap.MagneticGrid.ordered_mesh
#print axioms XuGap.MagneticGrid.Micro.mesh_cancel
#print axioms XuGap.MagneticGrid.localTest.original
