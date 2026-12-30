import StripBound.Inputs

/-! A transverse width for one class of strips, independent of the widths used for the others. -/
noncomputable section
namespace StripBound
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag LatticeDag.BoundsSplit
open scoped ComplexConjugate
variable {tr : Trajectory} {D : Notes tr} {i : ℕ}
variable {A : Finset Label} {d δ a b c t ℓ : ℝ} {μ ν : Fin 4} {u v w : Word}
variable {α : Type*} {f : α → Word} {x y z : List α} {H : ℕ}
variable {J : α → α} {θ : Fin 4 → Label → Label}
variable {h : ℝ} {L : Word → ℝ} {m : ℕ}
variable {r : ℕ} {B C X : ℝ} {S : List (Fin 4)}
open LatticeDag.FieldNodes
variable {𝒰 : Ultrafilter ℕ}
variable {n : ℕ} {Y : ℝ}
variable {s κ : ℝ} {G K : ℕ} {p : Mark} {A' : Finset Label}
structure Room (A : Finset Label) (h s κ : ℝ) (r : ℕ) (B t ℓ : ℝ) (w : Word) : Prop where
  labels : ∀ p ∈ w, p.1 ∈ A
  sep : List.Pairwise (Sep κ) w
  time : Band 0 (t+κ) (t+ℓ-κ) w
  space : InAxes transverseAxes s 1 w
  short : ∀ p ∈ w, ∃ a, Band 0 (a-s/2+1+h) (a+s/2-1-h) [p]
  test : BoundedTests r B w

theorem Band.subword (g : Band μ a b w) (l : u.Sublist w) :
    Band μ a b u :=
  fun _ e => g _ (l.subset e)

theorem Room.subword (g : Room A h s κ r B t ℓ w) (l : u.Sublist w) :
    Room A h s κ r B t ℓ u where
  labels _ e := g.labels _ (l.subset e)
  sep := g.sep.sublist l
  time := g.time.subword l
  space j e := (g.space j e).subword l
  short _ e := g.short _ (l.subset e)
  test _ e := g.test _ (l.subset e)

theorem space_mem {j : Fin 4} : j ∈ transverseAxes ↔ j ≠ 0 := by
  fin_cases j <;> decide

theorem InAxes.earlier (g : InAxes transverseAxes s δ w) (t : ℝ) :
    InAxes transverseAxes s δ (slide 0 t w) :=
  fun j e => (g j e).slide_other (space_mem.mp e) t

theorem InAxes.widen (g : InAxes transverseAxes s δ w) (h : s ≤ d) (k : κ ≤ δ) :
    InAxes transverseAxes d κ w :=
  fun j e => (g j e).widen (by linarith) (by linarith)

theorem Room.slab (g : Room A h s κ r B t ℓ w) (y : Width h d s G) (k : κ ≤ 1) :
    Slab A d κ 0 t (t+ℓ) w :=
  ⟨g.labels,g.sep,g.time,fun j e =>
    g.space.widen (by linarith [y.pos,y.fits] : s ≤ d) k _ (space_mem.mpr e)⟩

theorem Room.canonical (g : Room A h s κ r B t ℓ w) (y : Width h d s G) (k : κ ≤ 1) :
    Slab A d κ 0 0 ℓ (slide 0 (-t) w) := by
  simpa only [add_neg_cancel,add_right_comm t ℓ,zero_add] using (g.slab y k).slide_by (-t)

theorem bring_back (hh : 0 < h) (g : ∃ a, Band 0 (a-s/2+1+h) (a+s/2-1-h) w) :
    ∃ q : ℤ, Band 0 (-(s/2)+1) (s/2-1) (slide 0 (h*q) w) := by
  obtain ⟨a,g⟩ := g
  let k := ⌊-a/h⌋
  have x : (k:ℝ) * h ≤ -a := (le_div_iff₀ hh).mp (Int.floor_le _)
  have z : -a < ((k:ℝ)+1)*h := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one _)
  exact ⟨k,(g.slide_own _).widen (by linarith) (by linarith)⟩

#print axioms StripBound.Room
#print axioms StripBound.Band.subword
#print axioms StripBound.Room.subword
#print axioms StripBound.space_mem
#print axioms StripBound.InAxes.earlier
#print axioms StripBound.InAxes.widen
#print axioms StripBound.Room.slab
#print axioms StripBound.Room.canonical
#print axioms StripBound.bring_back

end StripBound
end
