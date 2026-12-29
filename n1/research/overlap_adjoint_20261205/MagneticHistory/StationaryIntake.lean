import CellTerminal
import XuGap.ActualStationaryHistoryProvider948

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

/-!
## The countable primary rows supply the exact stationary matrix in the patch
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

def historyPrice (s : Selection) (r : OriginalHistory Hist) :=
  r.ceiling * (chartPrice s+4/(r.a/2)^2)

theorem history_average (G : Matrix (FullIndex n) (FullIndex n) ℂ) :
    XuGap.ActualStationaryGraphReality948.spinAverage G = spinAverage G := by
  ext i j
  exact XuGap.ActualStationaryGraphReality948.average_entries G i j

theorem history_small (s : Selection) (h : 2*chartPrice s ≤ n) :
    chartPrice s*(n:ℝ)⁻¹^2 ≤ 1 := by
  have z := chart_positive s
  have p : (1:ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  rw [inv_pow,←div_eq_mul_inv,div_le_iff₀ (by positivity)]
  nlinarith

def historyStationary (s : Selection) (r : OriginalHistory Hist) (b : r.valid w)
    (h : 2*chartPrice s ≤ n)
    (v : NativeRows n Λ (r.terminalCost w) r.a (chartPrice s*(n:ℝ)⁻¹^2) 1) :
    Stationary (spinAverage v.raw) (historyPrice s r) := by
  have c := chart_positive s
  have g := r.ha
  have t : 0 ≤ r.ceiling := by unfold OriginalHistory.ceiling;linarith [r.hB1,r.hB2]
  let y := XuGap.ActualStationaryHistoryProvider948.raiseCeiling v (r.terminal_le w b)
  have p := y.raw_bound g (by positivity) (history_small s h) le_rfl
  have e : r.ceiling * (chartPrice s*(n:ℝ)⁻¹^2 + 1^2*Real.exp (-(r.a/2)*n)) ≤
      historyPrice s r*(n:ℝ)⁻¹^2 := by
    rw [historyPrice,mul_assoc,add_mul,one_pow,one_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add_left
      (XuGap.ActualStationaryHistoryRead948.wind_square (n:=n) (half_pos g)) _) t
  exact ⟨rootRate r.a,(rootRate_pos g).le,min_le_right _ _,by unfold historyPrice; positivity,
    average_real _,fun i => (average_row (G:=v.raw) (rootRate_pos g).le p.1 i).trans e,
    fun j => (average_col (G:=v.raw) (rootRate_pos g).le p.2 j).trans e⟩
end

/-!
## Transfer the entire signed witness when only the projected graph is real
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {p : PatchChoice} {W C ε : ℝ} {j K : ℕ} {x y : CellSpace}
variable {G H : Matrix (FullIndex n) (FullIndex n) ℂ} {F : Op n}

theorem history_graph_eq
    (h : graphC (occupiedNative j (seam A)) H = graphC (occupiedNative j (seam A)) G) :
    terminalGraph j A H = terminalGraph j A G ∧ sampledC j A H = sampledC j A G := by
  simp only [terminalGraph,sampledC,h,and_self]

theorem history_witness_eq
    (h : graphC (occupiedNative j (seam A)) H = graphC (occupiedNative j (seam A)) G)
    (w : Witness s C j K A H F) : Witness s C j K A G F := by
  obtain ⟨k,e⟩ := history_graph_eq h
  refine ⟨w.formula.trans k,w.idempotent,w.hermitian,?_,w.rank,w.kernel,w.four,w.opposite,
    w.reduced,w.compression,w.pair,?_⟩
  · rw [←e]
    exact w.range
  rw [←e]
  exact w.signed

theorem history_real_band (q : A ∈ patch (reference p.s.ε n) ((n:ℝ)⁻¹^4))
    (t : p.late W C n) (j : ℕ) : nativeReal (occupiedNative j (seam A)) := by
  have e := loss_ready t.2.1
  have u := p.p
  exact occupied_real (by positivity) (p.loops n A q) (by linarith only [e]) j

theorem history_raw_graph (q : A ∈ patch (reference p.s.ε n) ((n:ℝ)⁻¹^4))
    (t : p.late W C n) (a : nativeReal (graphC (occupiedNative j (seam A)) G)) :
    graphC (occupiedNative j (seam A)) (spinAverage G) =
      graphC (occupiedNative j (seam A)) G := by
  rw [←history_average]
  exact XuGap.ActualStationaryGraphReality948.average_graph _ _ (history_real_band q t j) a

theorem history_raw_witness (q : A ∈ patch (reference p.s.ε n) ((n:ℝ)⁻¹^4))
    (t : p.late W C n) (a : nativeReal (graphC (occupiedNative j (seam A)) G))
    (w : Witness p.s p.c j (3^p.j) A (spinAverage G) (terminalGraph j A (spinAverage G))) :
    Witness p.s p.c j (3^p.j) A G (terminalGraph j A G) := by
  have h := history_raw_graph q t a
  rw [←(history_graph_eq h).1]
  exact history_witness_eq h w
end

/-!
## One delay for every depth and countable unsymmetrized source at the primary price
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {p : PatchChoice} {W C ε : ℝ} {j K : ℕ} {x y : CellSpace}
variable {G H : Matrix (FullIndex n) (FullIndex n) ℂ} {F : Op n}

theorem history_terminal (b : FixedLines p.s x y) (r : OriginalHistory Hist)
    (h k : C(UnitBox,ℝ)) (e : 0 < ε) :
    ∃ L : ℕ, ∀ i l : ℕ, L ≤ l → ∀ n : ℕ, ∀ [NeZero n], n = 32*3^i*3^l →
    ∀ A ∈ patch (reference p.s.ε n) ((n:ℝ)⁻¹^4), ∀ j : ℕ,
    ∀ w : Hist, r.valid w →
    ∀ v : NativeRows n Λ (r.terminalCost w) r.a (chartPrice p.s*(n:ℝ)⁻¹^2) 1,
    nativeReal (graphC (occupiedNative j (seam A)) v.raw) →
    let F := terminalGraph j A v.raw
    Witness p.s p.c j (3^p.j) A v.raw F ∧
    ‖modeProjection F-limitingProjection p.s‖ ≤
      readRate p.s (totalPrice p.D (historyPrice p.s r))*(n:ℝ)⁻¹ ∧
    ∀ u z, PairedRead F u z → ‖modeRead h k u z-continuumPair h k x y‖ < ε := by
  obtain ⟨N,d⟩ := terminal_read (p:=p) b (historyPrice p.s r) (chartPrice p.s) h k e
  refine ⟨N,?_⟩
  intro i l m n _ side A q j w a v g
  obtain ⟨t,s⟩ := d i l m n side
  obtain ⟨u,z⟩ := s A q j _ (historyStationary p.s r a t.2.2 v)
  have f := (history_graph_eq (history_raw_graph q t g)).1
  refine ⟨history_raw_witness q t g u,?_⟩
  rw [←f]
  exact z

theorem history_signed (a : r.valid w) (t : p.late (historyPrice p.s r) (chartPrice p.s) n)
    (q : A ∈ patch (reference p.s.ε n) ((n:ℝ)⁻¹^4))
    (v : NativeRows n Λ (r.terminalCost w) r.a (chartPrice p.s*(n:ℝ)⁻¹^2) 1)
    (j : ℕ) :
    Witness p.s p.c j (3^p.j) A (spinAverage v.raw) (terminalGraph j A (spinAverage v.raw)) :=
  chosen_graph t q j (historyStationary p.s r a t.2.2 v)
end

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.history_average
#print axioms XuGap.MagneticGrid.history_small
#print axioms XuGap.MagneticGrid.history_graph_eq
#print axioms XuGap.MagneticGrid.history_witness_eq
#print axioms XuGap.MagneticGrid.history_real_band
#print axioms XuGap.MagneticGrid.history_raw_graph
#print axioms XuGap.MagneticGrid.history_raw_witness
#print axioms XuGap.MagneticGrid.history_terminal
#print axioms XuGap.MagneticGrid.history_signed
