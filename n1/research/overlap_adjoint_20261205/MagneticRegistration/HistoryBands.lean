import ConnectedHistory
import MarkedHistory
import TwistDensity

/-!
# The actual sampled bands on the marked and vacuum patches use one collected row family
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

theorem TaylorHistory.marked_band (h : TaylorHistory t σ) (b : t.side t.depth = S.n)
    (v : Chosen p S σ.provider.ceiling σ.provider.a r J R e)
    (q : U ∈ patch (center v.terminal) ((S.n:ℝ)⁻¹^4)) (k : ℕ) :
    let z := t.connected h.estimates b
    let d := v.band q k z
    d.H = sampledH k (seam U) ∧ d.C₀ = sampledC k U (t.terminal σ b U) ∧
    d.width = k ∧ d.F = terminalGraph k U (t.terminal σ b U) ∧
    Witness p.s p.c k (3^p.j) U (t.terminal σ b U) d.F ∧
    (∃ m, ∃ T : Reading d m, Nonempty (Ordered T)) ∧
    ∀ m, ∀ T : Reading d m, Ordered T →
      m+4 = 6*S.n^4 ∧ T.D.det = (T.D.det.re:ℂ) ∧
      (p.c/(S.n:ℝ))^(6*S.n^4-4) ≤ T.D.det.re := by
  let z := t.connected h.estimates b
  let d := v.band q k z
  have f : d.F = terminalGraph k U (t.terminal σ b U) :=
    (chosen_projection v q k z).2.trans (congrArg (terminalGraph k U) (t.connected_read h.estimates b U))
  have u : Witness p.s p.c k (3^p.j) U (t.terminal σ b U) d.F := by
    rw [f,←t.connected_read h.estimates b U]
    exact chosen_graph v.admitScale.large q k (connectedStationary z q v.admitScale.large.2.2)
  refine ⟨rfl,congrArg (sampledC k U) (t.connected_read h.estimates b U),rfl,f,u,
    chosen_frame v q k z,?_⟩
  intro l T o
  exact ⟨(congrArg (fun x => x+4) (reading_size d T).symm).trans u.rank,
    (ordered_volume p.s v.admitScale.large.1 q p.hc p.small T o).2⟩

theorem TaylorHistory.vacuum_band (h : TaylorHistory t σ) (b : t.side t.depth = S.n)
    (w : VacuumTime S σ.provider.ceiling σ.provider.a r W)
    (q : V ∈ patch 1 ((S.n:ℝ)⁻¹^2)) (k : ℕ) :
    let z := t.connected h.estimates b
    let d := w.band q k z
    d.H = sampledH k (seam V) ∧ d.C₀ = sampledC k V (t.terminal σ b V) ∧
    d.width = k ∧ d.F = terminalGraph k V (t.terminal σ b V) ∧
    FlatControl d vacuumD ∧ (∃ m, ∃ T : Reading d m, Nonempty (Ordered T)) ∧
    ∀ m, ∀ T : Reading d m, Ordered T → ∀ P : WordSum S.n,
      wordCost (vacuumRadius d vacuumD) P ≤ W*((S.n:ℝ)^4*(unitGrowth S.x/S.x)) →
      ∃ y, Tendsto (vacuumPart T P) atTop (𝓝 y) ∧ flatVolume S.n/2 ≤ y.re := by
  let z := t.connected h.estimates b
  have f := terminal_graph k vacuumD_pos.le (vacuum_loops q) w.sign (vacuumStationary z q w.large.1)
  have l := vacuum_chart w q k z
  refine ⟨rfl,congrArg (sampledC k V) (t.connected_read h.estimates b V),rfl,
    f.symm.trans (congrArg (terminalGraph k V) (t.connected_read h.estimates b V)),
    l,vacuum_order w q k z,?_⟩
  intro m T o P a
  exact vacuum_converges l o (a.trans w.small)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.TaylorHistory.marked_band
#print axioms XuGap.MagneticGrid.TaylorHistory.vacuum_band
