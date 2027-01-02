import LocalRatios.Decisions

/-! The generated rows can have different parent populations, tree masks, frozen values and active windows. Reinsert omitted zero rows before comparison. -/
namespace XuGap.LocalRatios
noncomputable section
open scoped BigOperators

open OccupiedCover ActualNativeFaceSelectorBall851 ActualStoredFaceSelectorPrice851
open ActualFiniteSU2OverlapU01 (Link Config advance)
open PhysicalWindows (Coordinate possible activeSet held keep parents liveLinks cell)
open ActualSelectedGramWindowBinding851 Sprint19
open Step17Source.Occupied.Marked
variable {l m r : ℕ} [NeZero l] [NeZero m] {I J F : Type}
    {o : Index} {r₀ : ℝ} {read : F → Finset (Link (l*m))}
    {a b : Coordinate (l*m)} {U : Finset (Site m)}

structure Table (I : Type) (o : Index) (r₀ : ℝ) (read : F → Finset (Link (l*m))) where
  raw : Rows (Coordinate (l*m)) F
  seeds : Finset (Site m)
  tree : Finset (Link (l*m))
  offset : Coordinate (l*m) → ℝ
  W : Sprint19.Windows I (Coordinate (l*m))
  mask : W.active = activeSet (liveLinks l m o seeds tree r₀)
  stencil : possible raw read

variable (x : Table I o r₀ read) (y : Table J o r₀ read)

def Table.rows := held (PhysicalWindows.frozen l m o x.seeds x.tree r₀) x.offset x.raw

def Table.live := liveLinks l m o x.seeds x.tree r₀

theorem Table.possible : possible x.rows read := x.stencil

def Local (x : Table I o r₀ read) (y : Table J o r₀ read) (U : Finset (Site m)) : Prop :=
  (∀ z ∈ U, z ∈ x.seeds ↔ z ∈ y.seeds) ∧
  ∀ a, cell l m o a ∈ U → (a.1 ∈ x.tree ↔ a.1 ∈ y.tree) ∧
    x.offset a = y.offset a ∧ Incident x.raw y.raw read a

variable [Fintype F]

theorem Table.gram :
    fullSelectedGram x.W (keep x.live read x.rows) = fullSelectedGram x.W x.rows :=
  PhysicalWindows.omit_gram x.mask x.possible

theorem Table.source :
    fullSelectedSource x.W (keep x.live read x.rows) = fullSelectedSource x.W x.rows :=
  PhysicalWindows.omit_source x.mask x.possible

end
end XuGap.LocalRatios
#print axioms XuGap.LocalRatios.Table
#print axioms XuGap.LocalRatios.Table.rows
#print axioms XuGap.LocalRatios.Table.live
#print axioms XuGap.LocalRatios.Table.possible
#print axioms XuGap.LocalRatios.Local
#print axioms XuGap.LocalRatios.Table.gram
#print axioms XuGap.LocalRatios.Table.source
