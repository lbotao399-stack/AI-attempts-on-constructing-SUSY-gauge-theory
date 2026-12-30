import RelativeThreshold
import MeshMonotone

/-!
# The same compact test at the terminal and microscopic grids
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

theorem mesh_unit (a : 2 < m) (i : FlatSite m) (x : MagCoord) :
    0 ≤ meshCell m (meshPoint i) x ∧ meshCell m (meshPoint i) x ≤ 1 := by
  refine ⟨mesh_nonneg a _ _,?_⟩
  have h := Finset.single_le_sum (s := Finset.univ)
    (f:=fun j : FlatSite m => meshCell m (meshPoint j) x)
    (fun j _ => mesh_nonneg a _ _) (Finset.mem_univ i)
  exact h.trans_eq (mesh_sum a x)

theorem sampled_cell (a : 2 < m) (i : FlatSite m) (n : ℕ) [NeZero n] :
    sampleBox n (meshBox a i) = testAt n (meshCell m (meshPoint i)) ∧
    unitTest (sampleBox n (meshBox a i)) := by
  refine ⟨rfl,fun x => ?_⟩
  change |meshCell m (meshPoint i) (unitSite x)| ≤ 1
  rw [abs_of_nonneg (mesh_unit a i _).1]
  exact (mesh_unit a i _).2

def Micro.meshColumn (b : Micro S) (a : 2 < m) (i j : FlatSite m) : Column b :=
  ⟨fun U => pieceRead U b.mass (meshCell m (meshPoint i)) (meshCell m (meshPoint j)),
    _,piece_meas _ _ _ _,fun U => piece_bounds U _ (mesh_unit a i) (mesh_unit a j)⟩

theorem mesh_quotient (b : Micro S) (a : 2 < m) (i j : FlatSite m) :
    (b.meshColumn a i j).compensated / b.vac.compensated =
      testPair b (meshCell m (meshPoint i)) (meshCell m (meshPoint j)) := by
  rw [Column.compensated,Column.compensated,mul_div_mul_left _ _ (Real.exp_pos _).ne',
    testPair,read_original _ _ _ (mesh_nonneg a _) (mesh_nonneg a _),Complex.ofReal_re]
  rfl

theorem mesh_exclusion (b : Micro S) (a : 2 < m) (i j : FlatSite m) (U : Config b.side) :
    b.vac.density U * (b.meshColumn a i j).density U = 0 := by
  obtain ⟨_,p₀,r₀⟩ := plus_choice b.side
  obtain ⟨_,p₁,r₁⟩ := fine_choice U
  unfold Column.density Micro.vac Micro.meshColumn
  simp only [emptyRead,pieceRead,r₀,r₁]
  by_cases h : barePair p₀.ket p₁.ket (testAt b.side (meshCell m (meshPoint i)))
      (testAt b.side (meshCell m (meshPoint j))) b.mass = 0
  · rw [h,Complex.zero_re,mul_zero,mul_zero]
  rw [(pair_sector p₀ p₁ h).2.2.2.2,Complex.zero_re,mul_zero,zero_mul]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.mesh_unit
#print axioms XuGap.MagneticGrid.sampled_cell
#print axioms XuGap.MagneticGrid.mesh_quotient
#print axioms XuGap.MagneticGrid.mesh_exclusion
