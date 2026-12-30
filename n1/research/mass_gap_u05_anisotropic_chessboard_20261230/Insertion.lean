import StripBound.Delay

/-! A single central insertion between two strictly positive states. -/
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
structure Fits (s : ℝ) (p : Mark) : Prop where
  pos : 0 < s
  compact : HasCompactSupport p.2
  band : ∀ x ∈ tsupport p.2, -s < x 0 ∧ x 0 < s

theorem Fits.flip (h : Fits s p) (θ : Fin 4 → Label → Label) : Fits s (reflM θ 0 p) := by
  refine ⟨h.pos,compact_flip h.compact _,fun x hx => ?_⟩
  have z := h.band _ (reflT_supp hx)
  simp only [flip_apply,ite_true] at z
  constructor <;> linarith

def advance (s : ℝ) (p : Mark) (w : Word) :=
  slide 0 s [p] ++ slide 0 (2*s) w

theorem slide_after (h : Positive w) (t : ℝ) : After t (slide 0 t w) :=
  after_move h.2 (axis 0 t)

theorem advance_positive (g : Fits s p) (h : Positive w) : Positive (advance s p w) := by
  have a : Ordered [p] := by simpa [Ordered] using g.compact
  have b : ∀ q ∈ slide 0 s [p], ∀ x ∈ tsupport q.2, 0 < x 0 ∧ x 0 < 2*s := by
    intro q hq x hx
    have e : q = shiftM (axis 0 s) p := by simpa [slide] using hq
    subst q
    have z := g.band _ (shiftT_supp hx)
    simp only [PiLp.sub_apply,component,ite_true] at z
    constructor <;> linarith
  have c : Before (2*s) (slide 0 s [p]) := fun q hq x hx => (b q hq x hx).2
  have d := slide_positive h (show 0 ≤ 2*s by linarith [g.pos])
  refine ⟨c.join (slide_after h _) (slide_order a _) d.1,fun q hq => ?_⟩
  rcases List.mem_append.mp hq with e|e
  · exact fun x hx => (b q e x hx).1
  exact d.2 q e

def Packet.act (K : Packet) (g : Fits s p) : Packet :=
  ⟨K.n,K.weight,fun j => advance s p (K.words j),fun j => advance_positive g (K.pos j)⟩

theorem bra_atom (o : Ops) (p : Mark) :
    bra o [p] = [(o.star p.1,reflT 0 p.2)] := rfl

theorem pair_advance (q : Laws S G o) (hu : Positive u) (hv : Positive v)
    (g : Fits s p) :
    pairing S o (advance s p u) v = pairing S o u (advance s (o.star p.1,reflT 0 p.2) v) := by
  have e := common_shift q.pts q.trans (bridge_order (advance_positive g hu) hv o) (axis 0 (2*s))
  change val S (slide 0 (2*s) (bra o (advance s p u) ++ v)) = _ at e
  conv_lhs at e =>
    rw [advance,bra_join,bra_time,bra_time,bra_atom,slide_append,slide_append,slide_twice,
      slide_twice,add_neg_cancel,slide_zero,show 2*s+-s = s by ring,List.append_assoc]
  exact e.symm

def Compatible (G : Points) (o : Ops) (θ : Fin 4 → Label → Label) : Prop :=
  ∀ V, θ 0 V - o.star V ∈ null G

theorem adjoint_pair (q : Laws S G o) (c : Compatible G o θ)
    (hu : Positive u) (hv : Positive v) (g : Fits s p) :
    pairing S o (advance s p u) v = pairing S o u (advance s (reflM θ 0 p) v) := by
  rw [pair_advance q hu hv g]
  have h := bridge_order hu (advance_positive (g.flip θ) hv) o
  exact (slot_null q.pts (u := bra o u) (v := slide 0 (2*s) v)
    (f := shiftT (axis 0 s) (reflT 0 p.2)) h (c _)).symm

theorem adjoint_act (q : Laws S G o) (c : Compatible G o θ)
    (F K : Packet) (g : Fits s p) :
    bracket S o (F.act g) K = bracket S o F (K.act (g.flip θ)) := by
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  exact congrArg (conj (F.weight i) * K.weight j * ·)
    (adjoint_pair q c (F.pos i) (K.pos j) g)

#print axioms StripBound.Fits
#print axioms StripBound.Fits.flip
#print axioms StripBound.advance
#print axioms StripBound.slide_after
#print axioms StripBound.advance_positive
#print axioms StripBound.Packet.act
#print axioms StripBound.bra_atom
#print axioms StripBound.pair_advance
#print axioms StripBound.Compatible
#print axioms StripBound.adjoint_pair
#print axioms StripBound.adjoint_act

end StripBound
end
