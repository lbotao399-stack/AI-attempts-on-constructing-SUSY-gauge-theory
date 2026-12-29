import MeshMatch

/-!
# One unmarked upper expansion and the local source on its exact chain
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

def meshQuotient (S : MagneticScales) (m : ℕ) :=
  S.volume * meshMargin S m / S.upper

theorem mesh_quotient_pos (S : MagneticScales) (m : ℕ) [NeZero m] :
    0 < meshQuotient S m :=
  div_pos (mul_pos S.volume_pos (mesh_margin_pos S m)) S.hu

def meshExpansion (v : Chosen p S σ.provider.ceiling σ.provider.a r J R e)
    (a : 2 < m) (i j : FlatSite m) (b : Micro S) : Prop :=
  ∃ (t : PrimaryHistory) (h : TaylorHistory t σ) (z : HistoryBonds t)
    (side : t.side t.depth = S.n) (L : σ.L = b.L) (N : t.depth = b.N),
    let Z := z.through (h.finest b side L N) side
    Nonempty (VacuumTags Z) ∧ h.meshMatch side v a i j Z

theorem meshExpansion.bound (g : StableMesh (σ:=σ) v a i j)
    (y : meshExpansion (σ:=σ) v a i j b) {M : ℕ} (m₀ : 0 < M) (time : fineTime p M b.side) :
    0 < b.vac.integral ∧ 0 < (b.meshColumn a i j).integral ∧
    b.vac.compensated ≤ S.upper ∧
    S.volume * meshMargin S m ≤ (b.meshColumn a i j).compensated ∧
    meshQuotient S m ≤ testPair b (meshCell m (meshPoint i)) (meshCell m (meshPoint j)) := by
  obtain ⟨t,h,z,side,L,N,⟨u⟩,q⟩ := y
  have c := vacuum_ceiling u
  have d := TaylorHistory.mesh_integral g q
  have p := (raw_sector_margins (b:=b) m₀ time).1
  have hv : 0 < b.vac.compensated := mul_pos (Real.exp_pos _) p
  have hp := mul_pos S.volume_pos (mesh_margin_pos S m)
  refine ⟨p,pos_of_mul_pos_right (hp.trans_le d) (Real.exp_pos (-b.u)).le,c,d,?_⟩
  rw [←mesh_quotient]
  exact (div_le_div_of_nonneg_left hp.le hv c).trans (div_le_div_of_nonneg_right d hv.le)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.mesh_quotient_pos
#print axioms XuGap.MagneticGrid.meshExpansion.bound
