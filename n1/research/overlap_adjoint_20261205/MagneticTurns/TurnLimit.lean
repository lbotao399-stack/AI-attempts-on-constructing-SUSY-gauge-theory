import TurnReturn

/-!
# The magnetic estimate at the original compensated bare weight
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open MeasureTheory Filter Topology
open scoped ENNReal
variable {S : MagneticScales} {b : Micro S}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩
variable [NeZero m] {a : 2 < m} {i j : FlatSite m} {C D : ℝ}
variable {t : PrimaryHistory} {σ : HistoryScale}
variable {p : PatchChoice} {R J r e y : ℝ}
variable {v₀ : Chosen p S σ.provider.ceiling σ.provider.a r J R e}
variable {U : Config S.n} {h : TaylorHistory t σ} {side : t.side t.depth = S.n}
variable {d : ℕ}
variable {z : Schedule t σ} {first : t.side 0 = b.side} {δ : ℕ → ℝ} {B : ℝ}
variable {W : ℝ}

def noiseStage (v₀ : Chosen p S σ.provider.ceiling σ.provider.a r J R e)
    (b : Micro S) (W B y : ℝ) : Prop :=
  ∃ (t : PrimaryHistory) (h : TaylorHistory t σ) (z : Schedule t σ)
    (side : t.side t.depth = S.n) (L : σ.L = b.L) (N : t.depth = b.N),
    z.endsBelow y ∧
    let first := h.finest b side L N
    let X := z.result h first side (vacuum b)
    (∃ V : Config S.n, ∃ q : V ∈ patch (center v₀.terminal) ((S.n:ℝ)⁻¹^4),
      unmarkedAt h side v₀ q (X.v V)) ∧
    0 ≤ W ∧ z.raw ∧ ∑ l : Fin b.N, z.noisePrice b l ≤ B

theorem noiseStage.bound (g : StableMesh (σ:=σ) v₀ a i j) (budget : 3 ≤ J)
    (away : meshApart i j) (safe : interiorSafe m ((2+3*W)/(S.n:ℝ)))
    (good : 0 < b.vac.integral) (parity : Even b.side)
    (st : noiseStage (σ:=σ) v₀ b W B y) :
    comparisonFloor S m (paidConstant S m B) (paidConstant S m B) 8 y <
      (b.meshReading i j).re ∧ (b.meshReading i j).im = 0 := by
  obtain ⟨t,h,z,side,L,N,cap,⟨V,q,c⟩,positive,raw,r⟩ := st
  have w : noiseInputs z i j S W := ⟨positive,raw,away,safe,side⟩
  exact w.return_pair g budget ((z.noise_calibrated L B).mpr r) c cap N L good parity

def noiseStages (v₀ : Chosen p S σ.provider.ceiling σ.provider.a r J R e)
    (Y : Boxes S) (u φ : ℕ → ℕ) (W B y : ℝ) :=
  ∃ᶠ w in inOrder, noiseStage (σ:=σ) v₀ (Y.meshStage u φ w) W B y

theorem noiseStages.select (g : StableMesh (σ:=σ) v₀ a i j) (budget : 3 ≤ J)
    (away : meshApart i j) (safe : interiorSafe m ((2+3*W)/(S.n:ℝ)))
    {Y : Boxes S} {u φ : ℕ → ℕ} (fine : StrictMono φ)
    (s : noiseStages (σ:=σ) v₀ Y u φ W B y) :
    ∃ᶠ w in inOrder, comparisonFloor S m (paidConstant S m B) (paidConstant S m B) 8 y <
      ((Y.meshStage u φ w).meshReading i j).re ∧
      ((Y.meshStage u φ w).meshReading i j).im = 0 := by
  obtain ⟨j₀,hj,L,hL⟩ := fixed_time p Y
  refine (s.and_eventually ((mesh_cutoff fine).eventually (eventually_ge_atTop L))).mono ?_
  intro w hw
  exact hw.1.bound g budget away safe (raw_sector_margins hj (hL _ _ hw.2)).1 (fixed_even Y _ _)

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.noiseStage.bound
#print axioms XuGap.MagneticGrid.Centered.noiseStages.select

/-!
# The limiting scalar with the two unchanged physical volume factors
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open MeasureTheory Filter Topology
open scoped ENNReal
variable {S : MagneticScales} {b : Micro S}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩
variable [NeZero m] {a : 2 < m} {i j : FlatSite m} {C D : ℝ}
variable {t : PrimaryHistory} {σ : HistoryScale}
variable {p : PatchChoice} {R J r e y : ℝ}
variable {v₀ : Chosen p S σ.provider.ceiling σ.provider.a r J R e}
variable {U : Config S.n} {h : TaylorHistory t σ} {side : t.side t.depth = S.n}
variable {d : ℕ}

variable {W : ℝ}

variable {G E F Y I J₀ α : Type*} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [AddCommGroup Y] [Module ℂ Y] {l : Filter α}
    {P₁ : Separated I E} {Q₁ : Separated J₀ F}
    {M : MovingProbes P₁ l} {N : MovingProbes Q₁ l}
    {R₀ : NeutralRing G E F Y} {m₀ : E →ₗ[ℂ] ℂ}
    {T : OrbitIdentity R₀ Q₁ m₀} {A : TestRows M} {B : TestRows N} {ξ : ℂ}

theorem noiseStages.original [l.NeBot] {B₀ : ℝ} (Y : Boxes S) {u φ : ℕ → ℕ}
    (st : StableMesh (σ:=σ) v₀ a i j) (budget : 3 ≤ J)
    (away : meshApart i j) (safe : interiorSafe m ((2+3*W)/(S.n:ℝ)))
    (large : StrictMono u) (fine : StrictMono φ)
    (test : localTest T A B (Y.meshStage u φ) inOrder i j ξ)
    (f : noiseStages (σ:=σ) v₀ Y u φ W B₀ y) :
    Tendsto (fun w => (Y.meshStage u φ w).spacing) inOrder (𝓝 0) ∧
    Tendsto (fun w : ℕ × ℕ => (3:ℝ)^(u w.1)) inOrder atTop ∧
    Tendsto (fun w => normalizedMass (Y.meshStage u φ w)
      (meshCell m (meshPoint i)) (meshCell m (meshPoint j))) inOrder
      (𝓝 (ξ * (↑(profileMass S (meshCell m (meshPoint i)) *
        profileMass S (meshCell m (meshPoint j))):ℂ))) ∧
    0 < comparisonFloor S m (paidConstant S m B₀) (paidConstant S m B₀) 8 y ∧
    comparisonFloor S m (paidConstant S m B₀) (paidConstant S m B₀) 8 y ≤ ξ.re ∧
      ξ.im = 0 ∧ ξ ≠ 0 := by
  obtain ⟨_,c,h⟩ := ordered_mesh Y large fine
  have v := f.select st budget away safe fine
  have hC := paidConstant_pos S m B₀
  have w₀ := ge_of_tendsto_of_frequently ((Complex.continuous_re.tendsto _).comp test.limit)
    (v.mono fun _ a => a.1.le)
  have r₀ := tendsto_nhds_unique_of_frequently_eq
    ((Complex.continuous_im.tendsto _).comp test.limit) tendsto_const_nhds (v.mono fun _ a => a.2)
  have positive := comparison_pos S m y hC hC (by norm_num : (0:ℝ) < 8)
  have ne : ξ ≠ 0 := by
    intro hx
    exact not_le.mpr positive (by simpa only [hx,Complex.zero_re] using w₀)
  refine ⟨c,h,?_,positive,w₀,r₀,ne⟩
  rw [mesh_physical_units S a i j]
  exact (test.limit.mul_const ((cellVolume S m ^ 2 : ℝ):ℂ)).congr'
    (Eventually.of_forall fun t => (Y.meshStage u φ t).mesh_cancel i j)

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.noiseStages.original
