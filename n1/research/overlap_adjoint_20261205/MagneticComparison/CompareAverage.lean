import CompareSignal

/-!
# Selecting one chart point from an averaged error, with no inverse vacuum density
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
variable {x y f g u v w : Fields n}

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
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by
  unfold linkMeasure
  infer_instance

theorem Choices.ceiling_one (P : Choices n k) {x : ℝ} (hx : 0 ≤ x) : 1 ≤ ceiling x k := by
  have h := integral_mono (bond_integrable (P.bond hx) 1)
    (integrable_const (ceiling x k)) (fun V => (P.range hx 1 V).2)
  rwa [(P.bond hx).unit,integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at h

theorem Schedule.lower (z : Schedule t σ) (h : TaylorHistory t σ)
    (first : t.side 0 = b.side) (side : t.side t.depth = S.n)
    (cap : z.endsBelow y) (N : t.depth = b.N) (good : 0 < b.vac.integral) (V : Config S.n) :
    b.vac.compensated * fraction y S.n ≤ (z.result h first side (vacuum b)).read V := by
  obtain ⟨_,P,T,x,hx,l,last⟩ := z.final_step first side (N.symm ▸ b.depth) cap
  rw [z.through_vacuum h first side,last]
  exact le_trans (mul_le_mul_of_nonneg_left ((fraction_mono l S.n).trans
    (le_mul_of_one_le_right (fraction_pos _ _).le (P.ceiling_one hx)))
      (mul_pos (Real.exp_pos _) good).le) (last_range hx P T b.vac V).1

def interiorLoss (i j : FlatSite m) (E : Loss n) (V : Config n) [NeZero n] : ℝ≥0∞ :=
  ⨆ k : RootColor n, ⨆ _ : inside m ≤ sampleProfile i n k.1,
  ⨆ l : RootColor n, ⨆ _ : inside m ≤ sampleProfile j n l.1,
  E (pointRow k) (pointRow l) V

theorem interior_le [NeZero n] (E : Loss n) (V : Config n) (k l : RootColor n)
    (u : inside m ≤ sampleProfile i n k.1) (w : inside m ≤ sampleProfile j n l.1) :
    E (pointRow k) (pointRow l) V ≤ interiorLoss i j E V :=
  le_iSup_of_le k (le_iSup_of_le u (le_iSup_of_le l (le_iSup_of_le w le_rfl)))

def patchFraction (v₀ : Chosen p S σ.provider.ceiling σ.provider.a r J R e) (y : ℝ) :=
  fraction y S.n * (linkMeasure S.n).real (patch (center v₀.terminal) ((S.n:ℝ)⁻¹^4))

theorem patch_fraction_pos (v₀ : Chosen p S σ.provider.ceiling σ.provider.a r J R e) (y : ℝ) :
    0 < patchFraction (σ:=σ) v₀ y :=
  mul_pos (fraction_pos _ _) (patch_positive _ (pow_pos (inv_pos.mpr (Nat.cast_pos.mpr S.hn)) _))

theorem one_from_patch {G : Config S.n → ℝ≥0∞} (good : 0 < b.vac.integral)
    (ok : Config S.n → Prop)
    (ae : ∀ᵐ V ∂(linkMeasure S.n).restrict (patch (center v₀.terminal) ((S.n:ℝ)⁻¹^4)), ok V)
    (small : (∫⁻ V, G V ∂linkMeasure S.n) <
      ENNReal.ofReal (b.vac.compensated * patchFraction (σ:=σ) v₀ y)) :
    ∃ V ∈ patch (center v₀.terminal) ((S.n:ℝ)⁻¹^4), ok V ∧
      G V ≤ ENNReal.ofReal (b.vac.compensated * fraction y S.n) := by
  by_contra! h
  let E := patch (center v₀.terminal) ((S.n:ℝ)⁻¹^4)
  have k : (∫⁻ _ in E, ENNReal.ofReal (b.vac.compensated * fraction y S.n) ∂linkMeasure S.n)
      ≤ ∫⁻ V, G V ∂linkMeasure S.n := by
    refine le_trans (lintegral_mono_ae ?_) (setLIntegral_le_lintegral E G)
    filter_upwards [ae,ae_restrict_mem (μ:=linkMeasure S.n) (patch_measurable _ _)] with V a r
    exact (h V r a).le
  have m : 0 < b.vac.compensated := mul_pos (Real.exp_pos _) good
  rw [setLIntegral_const] at k
  rw [patchFraction,←mul_assoc,ENNReal.ofReal_mul (mul_pos m (fraction_pos _ _)).le,
    ofReal_measureReal] at small
  exact (not_lt.mpr k) small

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.Choices.ceiling_one
#print axioms XuGap.MagneticGrid.Centered.Schedule.lower
#print axioms XuGap.MagneticGrid.Centered.interior_le
#print axioms XuGap.MagneticGrid.Centered.patch_fraction_pos
#print axioms XuGap.MagneticGrid.Centered.one_from_patch

/-!
# A physical lower bound from the unmarked expansion and averaged displacements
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
variable {x y f g u v w : Fields n}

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

def averaged (v₀ : Chosen p S σ.provider.ceiling σ.provider.a r J R e)
    (i j : FlatSite m) (b : Micro S) (C D y : ℝ) : Prop :=
  ∃ (t : PrimaryHistory) (h : TaylorHistory t σ) (z : Schedule t σ)
    (side : t.side t.depth = S.n) (L : σ.L = b.L) (N : t.depth = b.N),
    z.endsBelow y ∧
    let first := h.finest b side L N
    (∀ᵐ V ∂(linkMeasure S.n).restrict (patch (center v₀.terminal) ((S.n:ℝ)⁻¹^4)),
      ∀ q : V ∈ patch (center v₀.terminal) ((S.n:ℝ)⁻¹^4),
        unmarkedAt h side v₀ q ((z.result h first side (vacuum b)).v V)) ∧
    (∫⁻ V, interiorLoss i j (z.loss h first side (switchLoss b i j C D)) V ∂linkMeasure S.n)
      < ENNReal.ofReal (b.vac.compensated * patchFraction (σ:=σ) v₀ y)

theorem averaged.bound (st : StableMesh (σ:=σ) v₀ a i j) (budget : 3 ≤ J)
    (hc : 0 < C) (hd : 0 < D) (o : averaged (σ:=σ) v₀ i j b C D y)
    (good : 0 < b.vac.integral) (parity : Even b.side) :
    comparisonFloor S m C D 1 y ≤ (b.meshReading i j).re ∧ (b.meshReading i j).im = 0 := by
  obtain ⟨t,h,z,side,L,N,cap,ae,small⟩ := o
  let first := h.finest b side L N
  obtain ⟨V,q,r,l⟩ := one_from_patch (σ:=σ) (v₀:=v₀) (y:=y) good _ ae small
  obtain ⟨s,d,hs,hj,u⟩ := unmarkedAt.lines st budget (r q)
  apply z.return_pair h first side a i j hc hd zero_lt_one cap N good parity
    (pointRow s) (pointRow d) V
  · rw [mul_one]
    exact u.le
  rw [one_mul]
  exact (interior_le _ _ s d hs hj).trans (l.trans
    (ENNReal.ofReal_le_ofReal (z.lower h first side cap N good V)))

variable {G E F Y I J₀ α : Type*} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [AddCommGroup Y] [Module ℂ Y] {l : Filter α}
    {P₁ : Separated I E} {Q₁ : Separated J₀ F}
    {M : MovingProbes P₁ l} {N : MovingProbes Q₁ l}
    {R₀ : NeutralRing G E F Y} {m₀ : E →ₗ[ℂ] ℂ}
    {T : OrbitIdentity R₀ Q₁ m₀} {A : TestRows M} {B : TestRows N} {ξ : ℂ}

theorem averaged.original [l.NeBot] (Y : Boxes S) {u φ : ℕ → ℕ}
    (st : StableMesh (σ:=σ) v₀ a i j) (budget : 3 ≤ J) (hc : 0 < C) (hd : 0 < D)
    (large : StrictMono u) (fine : StrictMono φ)
    (d : localTest T A B (Y.meshStage u φ) inOrder i j ξ)
    (f : ∃ᶠ t in inOrder, averaged (σ:=σ) v₀ i j (Y.meshStage u φ t) C D y) :
    Tendsto (fun t => (Y.meshStage u φ t).spacing) inOrder (𝓝 0) ∧
    Tendsto (fun t : ℕ × ℕ => (3:ℝ)^(u t.1)) inOrder atTop ∧
    Tendsto (fun t => normalizedMass (Y.meshStage u φ t)
      (meshCell m (meshPoint i)) (meshCell m (meshPoint j))) inOrder
      (𝓝 (ξ * (↑(profileMass S (meshCell m (meshPoint i)) *
        profileMass S (meshCell m (meshPoint j))):ℂ))) ∧
    0 < comparisonFloor S m C D 1 y ∧ comparisonFloor S m C D 1 y ≤ ξ.re ∧
      ξ.im = 0 ∧ ξ ≠ 0 := by
  obtain ⟨_,c,h⟩ := ordered_mesh Y large fine
  obtain ⟨k,hk,L,hL⟩ := fixed_time p Y
  have j₀ : ∃ᶠ t in inOrder,
      comparisonFloor S m C D 1 y ≤ ((Y.meshStage u φ t).meshReading i j).re ∧
      ((Y.meshStage u φ t).meshReading i j).im = 0 := by
    refine (f.and_eventually ((mesh_cutoff fine).eventually (eventually_ge_atTop L))).mono ?_
    intro t u₀
    exact u₀.1.bound st budget hc hd (raw_sector_margins hk (hL _ _ u₀.2)).1 (fixed_even Y _ _)
  have w₀ := ge_of_tendsto_of_frequently ((Complex.continuous_re.tendsto _).comp d.limit)
    (j₀.mono fun _ h => h.1)
  have r₀ := tendsto_nhds_unique_of_frequently_eq
    ((Complex.continuous_im.tendsto _).comp d.limit) tendsto_const_nhds (j₀.mono fun _ h => h.2)
  have positive := comparison_pos S m y hc hd zero_lt_one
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

#print axioms XuGap.MagneticGrid.Centered.averaged.bound
#print axioms XuGap.MagneticGrid.Centered.averaged.original
