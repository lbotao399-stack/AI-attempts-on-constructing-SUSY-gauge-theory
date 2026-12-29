import MeshQuotient
import StableChoice
import FineQuotient

/-!
# The physical profile volumes cancel the mesh size in the scalar floor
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

def meshFloor (S : MagneticScales) :=
  S.volume * S.gauge * S.weight * S.reduced / (2 * S.upper * S.period^8)

theorem mesh_floor_pos (S : MagneticScales) : 0 < meshFloor S :=
  div_pos (mul_pos (mul_pos (mul_pos S.volume_pos S.gauge_pos) S.weight_pos) S.reduced_pos)
    (mul_pos (mul_pos (by norm_num) S.hu) (pow_pos S.period_pos 8))

theorem cell_mass_pos (S : MagneticScales) (m : ℕ) [NeZero m] : 0 < cellVolume S m :=
  mul_pos (pow_pos S.period_pos _) (pow_pos (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos m))) _)

theorem floor_scaling (S : MagneticScales) (m : ℕ) :
    meshFloor S * (cellVolume S m)^2 = meshQuotient S m := by
  have h := S.period_pos
  have g := S.hu
  unfold meshFloor meshQuotient meshMargin cellVolume
  rw [div_mul_eq_mul_div,div_eq_div_iff (by positivity) g.ne']
  ring

theorem mesh_physical_units (S : MagneticScales) (a : 2 < m) (i j : FlatSite m) :
    profileMass S (meshCell m (meshPoint i)) * profileMass S (meshCell m (meshPoint j)) =
      (cellVolume S m)^2 := by
  rw [mesh_mass a,mesh_mass a,pow_two]

def Micro.meshReading (b : Micro S) (i j : FlatSite m) :=
  normalizedMass b (meshCell m (meshPoint i)) (meshCell m (meshPoint j)) /
    ((cellVolume S m ^ 2 : ℝ) : ℂ)

theorem mesh_physical_read (a : 2 < m) (i j : FlatSite m) (q : Even b.side) :
    b.meshReading i j =
      ((testPair b (meshCell m (meshPoint i)) (meshCell m (meshPoint j)) /
        (cellVolume S m)^2 : ℝ) : ℂ) := by
  rw [Micro.meshReading,normalized_mass b q,testPair,
    read_original b _ _ (mesh_nonneg a _) (mesh_nonneg a _),Complex.ofReal_re,Complex.ofReal_div]

theorem meshExpansion.paid (g : StableMesh (σ:=σ) v a i j)
    (y : meshExpansion (σ:=σ) v a i j b) {M : ℕ} (m₀ : 0 < M) (time : fineTime p M b.side)
    (q : Even b.side) : meshFloor S ≤ (b.meshReading i j).re ∧ (b.meshReading i j).im = 0 := by
  rw [mesh_physical_read a i j q,Complex.ofReal_re,Complex.ofReal_im]
  rw [le_div_iff₀ (pow_pos (cell_mass_pos S m) 2),floor_scaling]
  exact ⟨(y.bound g m₀ time).2.2.2.2,rfl⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.mesh_floor_pos
#print axioms XuGap.MagneticGrid.cell_mass_pos
#print axioms XuGap.MagneticGrid.floor_scaling
#print axioms XuGap.MagneticGrid.mesh_physical_units
#print axioms XuGap.MagneticGrid.mesh_physical_read
#print axioms XuGap.MagneticGrid.meshExpansion.paid
