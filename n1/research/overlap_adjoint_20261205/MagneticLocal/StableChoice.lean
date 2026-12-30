import MeshReading

/-!
# One pair of smooth profiles fixed before the final scale and history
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

open scoped ContDiff

theorem stable_mesh (p : PatchChoice) (N : ℕ) :
    ∃ m : ℕ, ∃ _inst : NeZero m, ∃ a : 2 < m, N ≤ m ∧
    ∃ i j : FlatSite m,
      commonBox (meshCell m (meshPoint i)) (meshCell m (meshPoint j)) ∧
      tsupport (meshCell m (meshPoint i)) ×ˢ tsupport (meshCell m (meshPoint j)) ⊆ offPeriods ∧
      (∀ u ∈ ({i,j} : Set (FlatSite m)), ContDiff ℝ ∞ (meshCell m (meshPoint u)) ∧
        isPeriodic (meshCell m (meshPoint u))) ∧
      (∃ x y, FixedLines p.s x y ∧
        (m:ℝ)⁻¹^8 < (continuumPair (meshBox a i) (meshBox a j) x y).re) ∧
      ∀ σ : HistoryScale, ∀ B r J R : ℝ, 0 < r → 0 ≤ R →
      ∀ ε : ℝ → ℝ, (∀ᶠ z in atTop, 0 ≤ ε z) → Tendsto ε atTop (𝓝 0) →
      ∀ᶠ z : ℝ in atTop, ∀ l : ℕ, ((32*3^l:ℕ):ℝ) ≤ B*blockRadius z →
      ∀ S : MagneticScales, S.x = z → S.n = 32*3^l*3^(periodIndex z l) → S.c ≤ p.c →
        ∃ v : Chosen p S σ.provider.ceiling σ.provider.a r J R (ε z),
          StableMesh (σ:=σ) v a i j := by
  obtain ⟨m,inst,a,n,i,j,x,y,pair,_,_,box,away,c,t⟩ := registered_patch p N
  refine ⟨m,inst,a,n,i,j,box,away,fun u _ => ⟨mesh_regular a _,mesh_periodic m _⟩,
    ⟨x,y,pair,c⟩,?_⟩
  intro σ B r J R hr hR ε hε e
  have hC : 0 ≤ σ.provider.ceiling := by
    unfold XuGap.ActualStationaryHistoryProvider948.OriginalHistory.ceiling
    linarith only [σ.provider.hB1,σ.provider.hB2]
  have w : 0 ≤ connectedPrice p.s σ.provider.ceiling σ.provider.a :=
    rowPrice_nonneg hC (chart_positive p.s).le
  filter_upwards [t σ B r 0 J R hr le_rfl hR ε hε e,period_delay B 0,
    mesh_delay m p.D _ J R p.s p.p.le (total_price_pos _ _ p.p.le w) hR e] with z g d q
  intro l b S hz side hc
  obtain ⟨v,_,r⟩ := g l b S hz side hc
  have u := q S.n ((terminal_side (d l b)).1.trans_eq (congrArg Nat.cast side.symm))
  refine ⟨v,u.1,?_,?_⟩
  · intro L h h'
    rw [hz] at h
    exact u.2 L h h'
  intro T eq H k U p
  have j := (r T eq H).2.2.2.2 k U p
  exact ⟨j.2.2.1,j.2.2.2.1⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.stable_mesh
