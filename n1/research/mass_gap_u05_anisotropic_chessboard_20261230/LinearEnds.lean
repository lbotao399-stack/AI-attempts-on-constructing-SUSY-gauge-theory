import StripBound.Ends
import StripBound.Growth

/-! Extend an endpoint estimate through the given label span. The rate and strip width stay fixed. -/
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
variable {χ : Renormalization tr} {z₀ : MassLift.Scalar} {σ : Selection χ}
def Basic (D : Notes tr) (w : Word) := ∀ p ∈ w, p.1 ∈ D.G

theorem word_induction (D : Notes tr) (P : Word → Prop)
    (base : ∀ w, Basic D w → P w)
    (step : ∀ u v f, (∀ V ∈ D.G, P (u ++ (V,f) :: v)) → ∀ V, P (u ++ (V,f) :: v))
    (w : Word) : P w := by
  have a (w u : Word) (h : Basic D u) : P (u ++ w) := by
    induction w generalizing u with
    | nil => rw [List.append_nil];exact base _ h
    | cons p w ih =>
      refine step u w p.2 (fun V hV => ?_) p.1
      rw [← List.singleton_append,← List.append_assoc]
      apply ih
      intro q hq
      rcases List.mem_append.mp hq with e|e
      · exact h q e
      rw [List.mem_singleton.mp e]
      exact hV
  exact a w [] (by simp [Basic])

theorem EndAt.change (g : EndAt t ℓ (u ++ (V,f) :: v)) (W : Label) :
    EndAt t ℓ (u ++ (W,f) :: v) := by
  refine ⟨relabel g.ord _,?_,?_⟩
  · have a := g.lo
    simp only [After,List.forall_mem_append,List.forall_mem_cons] at a ⊢
    exact a
  · have a := g.hi
    simp only [Before,List.forall_mem_append,List.forall_mem_cons] at a ⊢
    exact a

def frame (L H : ℕ → Word) (d : ℕ → ℝ) (u : Word) (k : ℕ) :=
  L k ++ slide 0 (d k) u ++ H k

theorem frame_slot (L H : ℕ → Word) (d : ℕ → ℝ) (u v : Word) (V : Label) (f : Test) (k : ℕ) :
    frame L H d (u ++ (V,f) :: v) k = (L k ++ slide 0 (d k) u) ++
      (V,shiftT (axis 0 (d k)) f) :: (slide 0 (d k) v ++ H k) := by
  simp only [frame,slide,List.map_append,List.map_cons,List.append_assoc,List.cons_append]
  rfl

theorem frame_induction (q : PointClauses S G o) (h : Conventions D)
    (L H : ℕ → Word) (d Y : ℕ → ℝ) (t ℓ : ℝ)
    (a : ∀ w, Basic D w → EndAt t ℓ w → (∀ k, Ordered (frame L H d w k)) →
      Dominated Y (fun k => val S (frame L H d w k))) :
    ∀ w, EndAt t ℓ w → (∀ k, Ordered (frame L H d w k)) →
      Dominated Y (fun k => val S (frame L H d w k)) := by
  refine word_induction D _ a ?_
  intro u v f b V
  have hv : V ∈ Submodule.span ℂ D.G := by rw [h.span];trivial
  let R (V : Label) := EndAt t ℓ (u ++ (V,f) :: v) → (∀ k, Ordered (frame L H d
    (u ++ (V,f) :: v) k)) → Dominated Y (fun k => val S (frame L H d (u ++ (V,f) :: v) k))
  change R V
  have helper : ∀ V, (∀ k, Ordered (frame L H d (u ++ (V,f) :: v) k)) →
      (∀ W k, Ordered (frame L H d (u ++ (W,f) :: v) k)) ∧
      ∀ k, IsLinearMap ℂ (fun W => val S (frame L H d (u ++ (W,f) :: v) k)) := by
    simp only [frame_slot]
    exact fun V a => ⟨fun W k => relabel (a k) W,fun k => slot_linear q (a k)⟩
  induction hv using Submodule.span_induction with
  | mem V hv => exact b V hv
  | zero =>
    intro _ r
    exact (Dominated.zero Y).congr fun k => ((helper _ r).2 k).map_zero.symm
  | add V W _ _ j l =>
    intro g r
    obtain ⟨hv,z⟩ := helper _ r
    exact ((j (g.change V) (hv V)).add (l (g.change W) (hv W))).congr fun k =>
      ((z k).map_add V W).symm
  | smul c V _ j =>
    intro g r
    obtain ⟨hv,z⟩ := helper _ r
    exact ((j (g.change V) (hv V)).scale c).congr fun k => ((z k).map_smul c V).symm

#print axioms StripBound.Basic
#print axioms StripBound.word_induction
#print axioms StripBound.EndAt.change
#print axioms StripBound.frame
#print axioms StripBound.frame_slot
#print axioms StripBound.frame_induction

end StripBound
end
