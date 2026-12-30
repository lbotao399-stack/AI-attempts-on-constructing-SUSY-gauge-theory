import ApartCut
import ApartBound
import ApartChart

/-!
# Application of the separated estimate on one common mass-calibrated history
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

variable {M B ε W : ℝ} {k : ℕ}

def isolatedStage (v₀ : Chosen p S σ.provider.ceiling σ.provider.a r J R e)
    (b : Micro S) (i j : FlatSite m) (d k : ℕ) (W B M C ε y : ℝ) : Prop :=
  ∃ (t : PrimaryHistory) (h : TaylorHistory t σ) (z : Schedule t σ)
    (side : t.side t.depth = S.n) (L : σ.L = b.L) (N : t.depth = b.N),
    z.endsBelow y ∧
    let first := h.finest b side L N
    let H := z.paths h first side
    let X := z.result h first side (vacuum b)
    ∃ V : Config S.n, ∃ q : V ∈ patch (center v₀.terminal) ((S.n:ℝ)⁻¹^4),
      unmarkedAt h side v₀ q (X.v V) ∧
      ∃ T : factors z, measuredFactors T ∧
      (∃ s, localFactors T W s ∧ calibrated b s B) ∧
      ∀ [MeasurableSpace H.past] (A : historyLaw H), IsProbabilityMeasure A.law →
        Measure.map (Function.uncurry H.source) A.law = linkMeasure b.side →
        seen (z.product h first side (z.initial h)) → seen (z.product h first side T) →
        ∀ l, wellPlaced d i j l →
          Nonempty (separateAt l W σ.L b.N k (X.read V) M C ε
            (signedHeld b A (z.product h first side (z.initial h)) l V)
            (signedHeld b A (z.product h first side T) l V))

def paidConstant (S : MagneticScales) (m : ℕ) (B : ℝ) := coefficient S B / (inside m/2)

theorem paidConstant_pos (S : MagneticScales) (m : ℕ) [NeZero m] (B : ℝ) :
    0 < paidConstant S m B := div_pos (coefficient_pos _ _) (half_pos (inside_pos m))

theorem isolatedStage.bound (g : StableMesh (σ:=σ) v₀ a i j) (budget : 3 ≤ J)
    (away : separateCells i j) (wide : buffers (σ:=σ) v₀ m d)
    (u : 0 ≤ W) (window : 2*(2+3*W)+1 ≤ (d:ℝ))
    (good : 0 < b.vac.integral) (parity : Even b.side)
    (bM : 0 ≤ M) (bC : 0 ≤ C) (bε : 0 ≤ ε)
    (hi : highMargin σ.L k M ≤ 1/4) (lo : 4*C^4*ε ≤ 1/2)
    (st : isolatedStage (σ:=σ) v₀ b i j d k W B M C ε y) :
    comparisonFloor S m (paidConstant S m B) (paidConstant S m B) 2 y ≤
      (b.meshReading i j).re ∧ (b.meshReading i j).im = 0 := by
  obtain ⟨t,h,z,side,L,N,cap,V,q,c,T,meas,⟨s,p,f⟩,r⟩ := st
  let first := h.finest b side L N
  obtain ⟨inst,⟨A⟩,seenP,seenT⟩ := z.coupled_rows h first side T meas
  obtain ⟨unit,marg⟩ := z.original_measure h first side A
  have value := p.bound u N f h first side
  have safe := wide.1.mono (div_le_div_of_nonneg_right
    (by linarith only [window,u] : 2+3*W ≤ (d:ℝ)) (by positivity))
  refine return_four (z:=z) (first:=first) g budget away wide c cap N L good parity A seenP
    (z.product h first side T) (paidConstant_pos S m B) (fun x => value.fits safe V x i)
    (fun x => value.fits safe V x j) ?_
  intro l z₀
  obtain ⟨e₀⟩ := r A unit marg seenP seenT l z₀
  have p₀ : 0 ≤ (z.result h first side (vacuum b)).read V := by
    rw [z.through_vacuum h first side]
    exact terminal_sign _ _ _
  exact e₀.close z₀.distributed window (lt_trans (by decide : 1 < 3) σ.hL) p₀ bM bC bε hi lo

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.paidConstant_pos
#print axioms XuGap.MagneticGrid.Centered.isolatedStage.bound

/-!
# Original signed pair after selecting a single intermediate level before the two limits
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

def separatedStages (v₀ : Chosen p S σ.provider.ceiling σ.provider.a r J R e)
    (Y : Boxes S) (u φ : ℕ → ℕ) (i j : FlatSite m) (d : ℕ) (W y : ℝ) :=
  ∃ M : ℝ, 0 ≤ M ∧ ∃ᶠ k : ℕ in atTop, ∃ C : ℝ, 0 < C ∧
    ∀ ε : ℝ, 0 < ε → ∃ B, ∃ᶠ w in inOrder,
      isolatedStage (σ:=σ) v₀ (Y.meshStage u φ w) i j d k W B M C ε y

theorem separatedStages.select (g : StableMesh (σ:=σ) v₀ a i j) (budget : 3 ≤ J)
    (away : separateCells i j) (wide : buffers (σ:=σ) v₀ m d)
    (p₀ : 0 ≤ W) (window : 2*(2+3*W)+1 ≤ (d:ℝ))
    {Y : Boxes S} {u φ : ℕ → ℕ} (fine : StrictMono φ)
    (s : separatedStages (σ:=σ) v₀ Y u φ i j d W y) :
    ∃ C : ℝ, 0 < C ∧ ∃ᶠ w in inOrder,
      comparisonFloor S m C C 2 y ≤ ((Y.meshStage u φ w).meshReading i j).re ∧
      ((Y.meshStage u φ w).meshReading i j).im = 0 := by
  obtain ⟨M,bM,v⟩ := s
  obtain ⟨k,⟨C,c,h⟩,hi⟩ := (v.and_eventually
    (choose_high (lt_trans (by decide : 1 < 3) σ.hL) M)).exists
  obtain ⟨ε,e,lo⟩ := choose_low c
  obtain ⟨B,r⟩ := h ε e
  obtain ⟨j₀,hj,L,hL⟩ := fixed_time p Y
  refine ⟨_,paidConstant_pos S m B,
    (r.and_eventually ((mesh_cutoff fine).eventually (eventually_ge_atTop L))).mono ?_⟩
  intro w hw
  exact hw.1.bound g budget away wide p₀ window (raw_sector_margins hj (hL _ _ hw.2)).1
    (fixed_even Y _ _) bM c.le e.le hi lo

variable {G E F Y I J₀ α : Type*} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [AddCommGroup Y] [Module ℂ Y] {l : Filter α}
    {P₁ : Separated I E} {Q₁ : Separated J₀ F}
    {M : MovingProbes P₁ l} {N : MovingProbes Q₁ l}
    {R₀ : NeutralRing G E F Y} {m₀ : E →ₗ[ℂ] ℂ}
    {T : OrbitIdentity R₀ Q₁ m₀} {A : TestRows M} {B : TestRows N} {ξ : ℂ}

theorem separatedStages.original [l.NeBot] (Y : Boxes S) {u φ : ℕ → ℕ}
    (st : StableMesh (σ:=σ) v₀ a i j) (budget : 3 ≤ J) (away : separateCells i j)
    (wide : buffers (σ:=σ) v₀ m d) (p₀ : 0 ≤ W) (window : 2*(2+3*W)+1 ≤ (d:ℝ))
    (large : StrictMono u) (fine : StrictMono φ)
    (test : localTest T A B (Y.meshStage u φ) inOrder i j ξ)
    (f : separatedStages (σ:=σ) v₀ Y u φ i j d W y) :
    Tendsto (fun w => (Y.meshStage u φ w).spacing) inOrder (𝓝 0) ∧
    Tendsto (fun w : ℕ × ℕ => (3:ℝ)^(u w.1)) inOrder atTop ∧
    Tendsto (fun w => normalizedMass (Y.meshStage u φ w)
      (meshCell m (meshPoint i)) (meshCell m (meshPoint j))) inOrder
      (𝓝 (ξ * (↑(profileMass S (meshCell m (meshPoint i)) *
        profileMass S (meshCell m (meshPoint j))):ℂ))) ∧
    ∃ C, 0 < C ∧ 0 < comparisonFloor S m C C 2 y ∧ comparisonFloor S m C C 2 y ≤ ξ.re ∧
      ξ.im = 0 ∧ ξ ≠ 0 := by
  obtain ⟨_,c,h⟩ := ordered_mesh Y large fine
  obtain ⟨C,hC,v⟩ := f.select st budget away wide p₀ window fine
  have w₀ := ge_of_tendsto_of_frequently ((Complex.continuous_re.tendsto _).comp test.limit)
    (v.mono fun _ a => a.1)
  have r₀ := tendsto_nhds_unique_of_frequently_eq
    ((Complex.continuous_im.tendsto _).comp test.limit) tendsto_const_nhds (v.mono fun _ a => a.2)
  have positive := comparison_pos S m y hC hC (by norm_num : (0:ℝ) < 2)
  have ne : ξ ≠ 0 := by
    intro hx
    exact not_le.mpr positive (by simpa only [hx,Complex.zero_re] using w₀)
  refine ⟨c,h,?_,C,hC,positive,w₀,r₀,ne⟩
  rw [mesh_physical_units S a i j]
  exact (test.limit.mul_const ((cellVolume S m ^ 2 : ℝ):ℂ)).congr'
    (Eventually.of_forall fun t => (Y.meshStage u φ t).mesh_cancel i j)

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.separatedStages.select
#print axioms XuGap.MagneticGrid.Centered.separatedStages.original
