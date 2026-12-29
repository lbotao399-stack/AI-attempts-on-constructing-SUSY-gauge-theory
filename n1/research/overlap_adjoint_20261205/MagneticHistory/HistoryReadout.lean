import GraphIteration

noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators ComplexConjugate
open MeasureTheory Filter Topology Module Submodule
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Site Config Op)
open XuGap.ActualNativeStationaryRows (RowTerm)
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
open XuGap.ActualNativeStationaryGraph (stationaryWeight)
open XuGap.ActualNativePhysicalSignDefect (nativeRate)
open XuGap.ActualMagneticGraphProjector (graphC)
open XuGap.ActualStationaryHistoryProvider948 (OriginalHistory)
open XuGap.ActualStationaryCountableNative948 (NativeRows)
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5000
open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure)
open XuGap.MagneticFock947
open scoped ContDiff

/-!
## One threshold works for every depth, every label type and both graph readings
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {p : PatchChoice} {W C ε : ℝ} {j K : ℕ} {x y : CellSpace}
variable {G H : Matrix (FullIndex n) (FullIndex n) ℂ} {F : Op n}

local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
variable {S : MagneticScales} {σ : HistoryScale} {t : Blocking}

def Blocking.reads (t : Blocking) (b : t.side t.depth = n) (A : Config n) (j : ℕ)
    (G : Matrix (FullIndex n) (FullIndex n) ℂ) :=
  let H := (t.rowsAt b).raw A
  G = spinAverage H ∨ (G = H ∧ nativeReal (graphC (occupiedNative j (seam A)) H))

theorem blocking_terminal (b : FixedLines p.s x y) (σ : HistoryScale)
    (h k : C(UnitBox,ℝ)) (e : 0 < ε) :
    ∃ L : ℕ, ∀ i l : ℕ, L ≤ l → ∀ n : ℕ, ∀ [NeZero n], n = 32*3^i*3^l →
    ∀ A ∈ patch (reference p.s.ε n) ((n:ℝ)⁻¹^4), ∀ j : ℕ,
    ∀ t : Blocking, t.accepts σ → ∀ a : t.side t.depth = n,
    ∀ G, t.reads a A j G →
    let F := terminalGraph j A G
    Witness p.s p.c j (3^p.j) A G F ∧
    ‖modeProjection F-limitingProjection p.s‖ ≤
      readRate p.s (totalPrice p.D (historyPrice p.s σ.provider))*(n:ℝ)⁻¹ ∧
    ∀ u z, PairedRead F u z → ‖modeRead h k u z-continuumPair h k x y‖ < ε := by
  obtain ⟨N,d⟩ := terminal_read (p:=p) b (historyPrice p.s σ.provider) (chartPrice p.s) h k e
  refine ⟨N,?_⟩
  intro i l m n _ side A q j t g a G v
  obtain ⟨u,c⟩ := d i l m n side
  obtain ⟨w⟩ := t.stationary g a u.2.2 q
  have z := c A q j _ w
  rcases v with rfl | ⟨rfl,Y⟩
  · exact z
  have f := (history_graph_eq (history_raw_graph q u Y)).1
  refine ⟨history_raw_witness q u Y z.1,?_⟩
  rw [←f]
  exact z.2
end

/-!
## Strict separated reading on the same patch for every physical depth
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {p : PatchChoice} {W C ε : ℝ} {j K : ℕ} {x y : CellSpace}
variable {G H : Matrix (FullIndex n) (FullIndex n) ℂ} {F : Op n}

local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
variable {S : MagneticScales} {σ : HistoryScale} {t : Blocking}

theorem blocking_chart (p : PatchChoice) (N : ℕ) :
    ∃ m : ℕ, ∃ _inst : NeZero m, ∃ t : 2 < m, N ≤ m ∧
    ∃ (i j : FlatSite m) (x y : CellSpace), FixedLines p.s x y ∧
      commonBox (meshCell m (meshPoint i)) (meshCell m (meshPoint j)) ∧
      tsupport (meshCell m (meshPoint i)) ×ˢ tsupport (meshCell m (meshPoint j)) ⊆ offPeriods ∧
      (m:ℝ)⁻¹^8 < (continuumPair (meshBox t i) (meshBox t j) x y).re ∧
      ∀ σ : HistoryScale, ∀ B R : ℝ, 0 < R →
      ∀ᶠ z : ℝ in atTop, ∀ l : ℕ, ((32*3^l:ℕ):ℝ) ≤ B*blockRadius z →
      ∀ S : MagneticScales, S.x = z → S.n = 32*3^l*3^(periodIndex z l) → S.c ≤ p.c →
        ∃ d : Admitted p S σ.provider.ceiling σ.provider.a R, 0 < S.volume ∧
          S.volume ≤ (linkMeasure S.n).real (patch (center d.terminal) ((S.n:ℝ)⁻¹^4)) ∧
          ∀ A ∈ patch (center d.terminal) ((S.n:ℝ)⁻¹^4), good d.terminal A ∧
          ∀ k : ℕ, ∀ w : Blocking, w.accepts σ → ∀ b : w.side w.depth = S.n,
          ∀ G, w.reads b A k G →
          let F := terminalGraph k A G
          Witness p.s S.c k (3^p.j) A G F ∧
          (∃ u v, PairedRead F u v) ∧
          ∀ u v, PairedRead F u v → ∀ e : ℂ, ‖e‖ ≤ (m:ℝ)⁻¹^8/4 →
            (m:ℝ)⁻¹^8/2 < (modeRead (meshBox t i) (meshBox t j) u v + e).re := by
  obtain ⟨x,y,a,_⟩ := history_fixed_modes p
  obtain ⟨m,b,t,h⟩ := chart_order p.s N
  haveI : NeZero m := ⟨by omega⟩
  obtain ⟨i,j,q,u⟩ := fixed_cells t a h
  refine ⟨m,inferInstance,t,b,i,j,x,y,a,common_mesh t q,apart_mesh t q,u,?_⟩
  intro σ B R pos
  obtain ⟨L,v⟩ := blocking_terminal (p:=p) a σ (meshBox t i) (meshBox t j)
    (by positivity : 0 < (m:ℝ)⁻¹^8/4)
  filter_upwards [admitted_eventually p σ.provider.ceiling σ.provider.a B pos,period_delay B L] with z l₀ l₁
  intro l b S e y₀ c
  obtain ⟨d,_⟩ := l₀ l b S e y₀ c
  refine ⟨d,S.volume_pos,haar_volume _ _ d.terminal.chart,?_⟩
  intro A s
  refine ⟨terminal_admission d.terminal s,?_⟩
  intro k w hw ρ G g
  obtain ⟨Y,_,D⟩ := v l (periodIndex z l) (l₁ l b).le S.n y₀ A s k w hw ρ G g
  have W := history_lower_witness S.hc.le c Y
  obtain ⟨v₁,h₁,v₂,h₂,a₁,a₂,e₁,f,_⟩ := W.pair
  exact ⟨W,⟨v₁,v₂,h₁,h₂,a₁,a₂,e₁,f⟩,fun _ _ p₁ => stable_real u (D _ _ p₁)⟩
end

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.blocking_terminal
#print axioms XuGap.MagneticGrid.blocking_chart
