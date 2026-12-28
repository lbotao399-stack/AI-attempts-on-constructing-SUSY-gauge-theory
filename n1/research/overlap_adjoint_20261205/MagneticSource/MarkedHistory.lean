import MarkedPatch

/-!
# From rooted and shared ordinary word estimates to the signed expansion
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
open Filter Topology MeasureTheory
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure)
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
variable {S : MagneticScales} {K : ℕ} {U : Config S.n} {B D : ℝ} {s : Selection}
variable {d : Band U B} {m : ℕ} {Z : Reading d m}
variable {L : List Stencil} {z : Increments S.n} {b e : ℝ}
variable {x W R J r C a : ℝ} {p : PatchChoice}
variable {v : Chosen p S C a r J R e}
variable {q : U ∈ patch (center v.terminal) ((S.n:ℝ)⁻¹^4)}

structure Marked (v : Chosen p S C a r J R e)
    (q : U ∈ patch (center v.terminal) ((S.n:ℝ)⁻¹^4)) (b : ℝ) where
  width : ℕ
  rows : ConnectedRows S.n C a
  localList : List Stencil
  flat : normalizedTest localList
  paths : shortList localList S.x R
  mass : stencilMass localList ≤ J
  terms : Increments S.n
  prices : NormalTerms (v.band q width rows) p.D p.s localList
    (gridProbe S.n 0 (3^p.j)) (gridProbe S.n Real.pi (3^p.j)) terms e
  exponent : ℝ
  lower : -S.C*(1+S.x)*(S.n:ℝ)^4 ≤ exponent
  original : ∀ m, ∀ Z : Reading (v.band q width rows) m, Ordered Z →
    Represents S exponent Z terms b

theorem marked_expansion (a : Marked v q b) :
    Nonempty (Expansion S (3^p.j) v.terminal.B U b) := by
  obtain ⟨m,T,⟨ord⟩⟩ := chosen_frame v q a.width a.rows
  obtain ⟨small,short,good⟩ := fits_budget (v.band q a.width a.rows)
    (chosen_projection v q a.width a.rows).1 v.length a.paths a.mass
  exact full_expansion v.terminal p.p.le (p.loops _ U q) q ord a.flat
    a.prices small short good a.exponent a.lower (a.original m T ord)

theorem marked_lower (a : Marked v q b) : margin S ≤ b :=
  expansion_lower v.terminal q (marked_expansion a).some

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.marked_expansion
#print axioms XuGap.MagneticGrid.marked_lower
