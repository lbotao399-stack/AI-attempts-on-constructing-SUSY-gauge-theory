import StripBound.Repeated
import StripBound.Room

/-! The same localized profiles and derivative budget work on both sides of the time reflection. -/
noncomputable section
namespace StripBound
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag LatticeDag.BoundsSplit
open scoped ComplexConjugate
open LatticeDag.FieldNodes
variable {o : Ops} {G : Points} {S : Schwinger}
variable {u v w z : Word} {p q : Mark} {f g : Test} {U V W : Label}
variable {a b t s δ ℓ ε : ℝ} {x y : E4} {j k m n : ℕ}
variable {θ : Fin 4 → Label → Label}
variable {F K : Packet}
variable {l l' : Word} {N M r : ℕ} {A : Finset Label} {h B X R κ : ℝ}
variable {tr : Trajectory} {D : Notes tr} {P : Budget D A}
structure Small (A : Finset Label) (R : ℝ) (r : ℕ) (ε : ℝ) (p : Mark) : Prop where
  label : p.1 ∈ A
  compact : HasCompactSupport p.2
  time : Band 0 (-(ε/2)) (ε/2) [p]
  space : InAxes transverseAxes R 1 [p]
  test : BoundedTests r 1 [p]

theorem Small.fits (a : Small A R r ε p) (e : 0 < ε) (h : 3*ε/4 ≤ s) : Fits s p := by
  refine ⟨by linarith,a.compact,?_⟩
  intro x hx
  have z := a.time p List.mem_cons_self _ hx
  constructor <;> linarith

theorem Small.flip (a : Small A R r ε p) (b : Family D A) :
    Small A R r ε (reflM D.θ 0 p) := by
  refine ⟨b.close 0 _ a.label,compact_flip a.compact _,?_,?_,a.test.reflect D.θ 0⟩
  · have e := a.time.flip_own D.θ
    rw [neg_neg] at e
    exact e
  exact fun j hj => (a.space j hj).flip_other (space_mem.mp hj) _

theorem Small.next (a : Small A R r ε p) (b : Family D A) (n : ℕ) :
    Small A R r ε (nextMark D.θ p n) := by
  induction n with
  | zero => exact a
  | succ n ih => exact ih.flip b

theorem Small.switches (a : Small A R r ε p) (b : Family D A) (n : ℕ) :
    ∀ q ∈ StripBound.switches D.θ p n, Small A R r ε q := by
  induction n with
  | zero => simp [StripBound.switches]
  | succ n ih =>
    intro q hq
    rcases List.mem_cons.mp hq with e|e
    · exact e.symm ▸ a.next b n
    exact ih _ e

theorem mirror_profiles (h : ∀ p ∈ l, Small A R r ε p) (b : Family D A) :
    ∀ q ∈ mirror (reflM D.θ 0) l, Small A R r ε q := by
  intro q hq
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hq)
  exact (h p hp).flip b

theorem Small.slab (a : Small A R r ε p) (k : ε ≤ 1) (h : 3*ε/4 ≤ s) :
    Slab A R (ε/4) 0 0 (2*s) (slide 0 s [p]) := by
  have g : Slab A R (ε/4) 0 (-s) s [p] := by
    refine ⟨by simpa using a.label,by simp,a.time.widen (by linarith) (by linarith),?_⟩
    exact fun j hj => (a.space j (space_mem.mpr hj)).widen (by linarith) (by linarith)
  simpa only [neg_add_cancel,two_mul] using g.slide_by s

#print axioms StripBound.Small
#print axioms StripBound.Small.fits
#print axioms StripBound.Small.flip
#print axioms StripBound.Small.next
#print axioms StripBound.Small.switches
#print axioms StripBound.mirror_profiles
#print axioms StripBound.Small.slab

end StripBound
end
