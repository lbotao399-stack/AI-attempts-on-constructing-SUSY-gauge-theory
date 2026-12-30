import HistoryResidue
import MatchedQuotient

/-!
# One pair of separated test cells on every common vacuum and magnetic registration
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators ComplexConjugate
open Filter Topology Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeTorusWeight (Site)
open XuGap.ActualMagneticSignedPaths (Step)
open XuGap.ActualNativeStationaryRows (RowTerm)
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5000

variable {m n k : ℕ} [NeZero n] [NeZero m] {a M : ℝ}
variable {Λ : Type} {i j : FullIndex n} {A : Config n}

variable {σ : HistoryScale} {t : PrimaryHistory}

open XuGap.MagneticFock947
open Module Submodule
variable {S : MagneticScales} {p : PatchChoice} {W R J r e : ℝ}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
variable {v : Chosen p S σ.provider.ceiling σ.provider.a r J R e}
variable {w : VacuumTime S σ.provider.ceiling σ.provider.a r W}
variable {U V : Config S.n}

open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure)
variable {b : Micro S} {d : ℝ}
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩

local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance

open XuGap.NativePTransitions947 (Vec)
open XuGap.ActualFiniteSU2OverlapU01 (Op)
open scoped ContDiff
variable {s : Selection} {X Y : CellSpace} {F : Op n} {ζ : ℂ}

theorem registered_patch (p : PatchChoice) (N : ℕ) :
    ∃ m : ℕ, ∃ _inst : NeZero m, ∃ d : 2 < m, N ≤ m ∧
    ∃ (i j : FlatSite m) (x y : CellSpace), FixedLines p.s x y ∧
      (∀ X ∈ ({x,y} : Set CellSpace), weakCell p.s.ε X ∧
        ∃! f : Vec → Fiber, ∃ a : ContDiff ℝ ∞ f,
          periodicColor f ∧ harmonic p.s.ε f ∧ physicalField a.continuous = X) ∧
      finrank ℂ (LinearMap.range (modeMap p.s)) = 4 ∧
      commonBox (meshCell m (meshPoint i)) (meshCell m (meshPoint j)) ∧
      tsupport (meshCell m (meshPoint i)) ×ˢ tsupport (meshCell m (meshPoint j)) ⊆ offPeriods ∧
      (m:ℝ)⁻¹^8 < (continuumPair (meshBox d i) (meshBox d j) x y).re ∧
      ∀ σ : HistoryScale, ∀ B r W J R : ℝ, 0 < r → 0 ≤ W → 0 ≤ R →
      ∀ ε : ℝ → ℝ, (∀ᶠ z in atTop, 0 ≤ ε z) → Tendsto ε atTop (𝓝 0) →
      ∀ᶠ z : ℝ in atTop, ∀ l : ℕ, ((32*3^l:ℕ):ℝ) ≤ B*blockRadius z →
      ∀ S : MagneticScales, S.x = z → S.n = 32*3^l*3^(periodIndex z l) → S.c ≤ p.c →
        ∃ v : Chosen p S σ.provider.ceiling σ.provider.a r J R (ε z),
        ∃ w : VacuumTime S σ.provider.ceiling σ.provider.a r W,
        ∀ t : PrimaryHistory, ∀ b : t.side t.depth = S.n, ∀ h : TaylorHistory t σ,
          let rows := t.connected h.estimates b
          h.matches ∧ (∀ i j, (rows.R i j).card ≤ 3*(slotCount S.n+(slotCount S.n)^2)) ∧
          (∀ A, rows.raw A = ((t.build σ.L).rowsAt b).raw A) ∧
          (∀ k : ℕ, ∀ V : Config S.n, ∀ q : V ∈ patch 1 ((S.n:ℝ)⁻¹^2),
            let D := w.band q k rows
            D.F = terminalGraph k V (t.terminal σ b V) ∧ FlatControl D vacuumD) ∧
          ∀ k : ℕ, ∀ U : Config S.n, ∀ q : U ∈ patch (center v.terminal) ((S.n:ℝ)⁻¹^4),
            let F := (v.band q k rows).F
            let c := readRate p.s (totalPrice p.D (historyPrice p.s σ.provider))*(S.n:ℝ)⁻¹
            F = terminalGraph k U (t.terminal σ b U) ∧
            Witness p.s S.c k (3^p.j) U (t.terminal σ b U) F ∧
            (∃ u v, PairedRead F u v) ∧
            (∀ u v, PairedRead F u v → ∀ e : ℂ, ‖e‖ ≤ (m:ℝ)⁻¹^8/4 →
              (m:ℝ)⁻¹^8/2 < (modeRead (meshBox d i) (meshBox d j) u v + e).re) ∧
            ‖modeProjection F-limitingProjection p.s‖ ≤ c ∧
            ∀ ζ : ℂ, 0 < ‖ζ‖ → ‖ζ‖ < p.s.ε/96 → ∀ Y : CellSpace,
              ∃! X, weakGraph p.s X (Y+ζ • X) ∧
                ‖modeProjection F Y + ζ • X‖ ≤ (c + ‖ζ‖*(p.s.ε/96-‖ζ‖)⁻¹)*‖Y‖ := by
  obtain ⟨m,a,d,u,i,j,x,y,t,f,g,q,s⟩ := fitted_patch p N
  refine ⟨m,a,d,u,i,j,x,y,t,?_,(smooth_four p.s).2,f,g,q,?_⟩
  · intro X e
    have k : X ∈ continuumSpace p.s := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at e
      rcases e with rfl|rfl
      · exact t.left
      · exact t.right
    exact ⟨(weak_iff_fixed _ _).mpr k,(fixed_iff_section _ _).mp k⟩
  intro σ B r W J R hr hW hR ε e e'
  have hC : 0 ≤ σ.provider.ceiling := by
    unfold XuGap.ActualStationaryHistoryProvider948.OriginalHistory.ceiling
    linarith only [σ.provider.hB1,σ.provider.hB2]
  obtain ⟨L,hL⟩ := uniform_residue p σ
  filter_upwards [s σ B r hr,chosen_eventually p _ σ.provider.a r J R B hC hr hR e e',
    vacuum_eventually _ σ.provider.a r W B hC hr hW,period_delay B L] with z r₀ r₁ r₂ r₃
  intro l b S hz side c
  obtain ⟨d₀,_,_,A⟩ := r₀ l b S hz side c
  let v := r₁ l b S hz side c
  let w := r₂ l b S hz side
  refine ⟨v,w,?_⟩
  intro T eq h
  refine ⟨h.fitted.1,T.connected_size h.estimates eq,T.connected_raw h.estimates eq,?_,?_⟩
  · intro k V b
    have t₀ := (h.vacuum_band eq w b k).2.2.2
    exact ⟨t₀.1,t₀.2.1⟩
  intro k U b₀
  have t₀ := (h.marked_band eq v b₀ k).2.2.2.1
  have t₁ := ((A U b₀).2 k T eq h).2.2
  have t₂ := hL l _ (r₃ l b).le S side r J R (ε z) v U b₀ k T eq h
  refine ⟨t₀,?_,?_,?_,t₂⟩
  · rw [t₀]
    exact t₁.1
  · rw [t₀]
    exact t₁.2.1
  · rw [t₀]
    exact t₁.2.2

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.registered_patch
