import HistoryBands
import JetBounds

/-!
# One ordered expansion at the restored graph suffices on each patch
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

def atMarked (h : TaylorHistory t σ) (side : t.side t.depth = S.n)
    (v : Chosen p S σ.provider.ceiling σ.provider.a r J R e)
    (q : U ∈ patch (center v.terminal) ((S.n:ℝ)⁻¹^4)) (k : ℕ) (d : ℝ) : Prop :=
  let D := v.band q k (t.connected h.estimates side)
  ∃ (L : List Stencil) (z : Increments S.n) (x : ℝ), normalizedTest L ∧
    shortList L S.x R ∧ stencilMass L ≤ J ∧
    NormalTerms D p.D p.s L (gridProbe S.n 0 (3^p.j)) (gridProbe S.n Real.pi (3^p.j)) z e ∧
    -S.C*(1+S.x)*(S.n:ℝ)^4 ≤ x ∧
    ∃ m, ∃ T : Reading D m, Nonempty (Ordered T) ∧ Represents S x T z d

def atVacuum (h : TaylorHistory t σ) (side : t.side t.depth = S.n)
    (w : VacuumTime S σ.provider.ceiling σ.provider.a r W)
    (q : V ∈ patch 1 ((S.n:ℝ)⁻¹^2)) (k : ℕ) (d : ℝ) : Prop :=
  let D := w.band q k (t.connected h.estimates side)
  ∃ (P : WordSum S.n) (x : ℝ),
    wordCost (vacuumRadius D vacuumD) P ≤ W*((S.n:ℝ)^4*(unitGrowth S.x/S.x)) ∧
    -S.C*(1+S.x)*(S.n:ℝ)^4 ≤ x ∧ ∃ m, ∃ T : Reading D m, Nonempty (Ordered T) ∧
    Tendsto (fun l => Real.exp x * (vacuumPart T P l).re) atTop (𝓝 d)

variable {h : TaylorHistory t σ} {side : t.side t.depth = S.n}

theorem atMarked.lower {q : U ∈ patch (center v.terminal) ((S.n:ℝ)⁻¹^4)}
    (a : atMarked h side v q k d) : margin S ≤ d := by
  obtain ⟨L,z,x,tst,paths,mass,price,floor,m,T,⟨o⟩,rep⟩ := a
  let l := t.connected h.estimates side
  obtain ⟨u,c,g⟩ := fits_budget (v.band q k l)
    (chosen_projection v q k l).1 v.length paths mass
  exact expansion_lower v.terminal q
    (full_expansion v.terminal p.p.le (p.loops _ U q) q o tst price u c g x floor rep).some

theorem atVacuum.lower {q : V ∈ patch 1 ((S.n:ℝ)⁻¹^2)}
    (a : atVacuum h side w q k d) : vacuumMargin S ≤ d := by
  obtain ⟨P,x,price,floor,m,T,⟨o⟩,rep⟩ := a
  obtain ⟨c,g,l⟩ := (h.vacuum_band side w q k).2.2.2.2.2.2 m T o P price
  have y := tendsto_nhds_unique rep
    (((Complex.continuous_re.tendsto c).comp g).const_mul (Real.exp x))
  rw [y]
  exact mul_le_mul (Real.exp_le_exp.mpr floor) l (half_pos (flat_volume_pos _)).le
    (Real.exp_pos _).le

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.atMarked.lower
#print axioms XuGap.MagneticGrid.atVacuum.lower
