import XuGap.WardFrame
import XuGap.WardPositions

/-!
# Product, left-source signs, inverse and equations on one measurement

The scalar, multiplication and translation factors are multiplied in
that order. No other copy of the exterior word is used.
-/

noncomputable section
namespace XuGap.Measured.Frame

variable {R X E I J F : Type*} [CommRing R] [AddCommGroup X]
    [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
    (P : Frame R X E) (f r : I → X) (n : I → I → R)

/-- Three-factor expansion, in operator order. -/
def ordered (x : E) (l : List I) : E :=
  factors (fun i => -P.C (r i)) (fun i => P.A (f i + r i)) (P.scalar f r n) x l

/-- Entire coefficient of the product with external Grassmann letters on the left. -/
def observe (x : E) (l : List I) : E :=
  reversal R l.length • P.ordered f r n x l

theorem ordered_packet (x : E) (l : List I) :
    P.ordered f r n x l = packet (P.entry f r) (P.joint f r n) l x := by
  rw [ordered, factors_packet _ _ _ _ (P.crossing f r)]
  simp only [paired_contact]
  rfl

theorem observe_measured (x : E) (l : List I) :
    P.observe f r n x l = measured (P.entry f r) (P.joint f r n) l x := by
  rw [observe, ordered_packet]
  rfl

theorem observe_empty (x : E) : P.observe f r n x [] = x := by
  rw [observe_measured, measured_empty]

theorem observe_two (x : E) (i j : I) :
    P.observe f r n x [i,j] =
    -(P.entry f r i (P.entry f r j x) + (P.k (r i) (f j) + n i j) • x) := by
  rw [observe_measured, measured_pair, joint]

/-- The shifted factors as a single array of linear operators. -/
def product (l : List I) : E →ₗ[R] E :=
  packet (P.entry f r) (P.joint f r n) l

/-- The inverse has the transposed pair term and the opposite odd columns. -/
def undo (l : List I) : E →ₗ[R] E :=
  packet (fun i => -P.entry f r i) (fun i j => P.joint f r n j i) l

theorem inverse_first (hn : ∀ i j, n i j = -n j i) (x : E) (l : List I) :
    shuffle (P.undo f r n) (P.ordered f r n x) l = body x l := by
  rw [funext (P.ordered_packet f r n x)]
  exact recover_left _ _ (P.entry_compatible f r n hn) x l

theorem inverse_last (hn : ∀ i j, n i j = -n j i) (x : E) (l : List I) :
    shuffle (P.product f r n) (fun k => P.undo f r n k x) l = body x l :=
  recover_right _ _ (P.entry_compatible f r n hn) x l

theorem observe_pass (g h : X) (l : List I) (x : E) :
    (-1 : R) ^ l.length • P.equation g h (P.observe f r n x l) =
      P.observe f r n (P.equation g h x) l - mark (P.hit f r g h) (P.observe f r n x) l := by
  rw [funext (P.observe_measured f r n x), funext (P.observe_measured f r n (P.equation g h x))]
  exact measured_pass _ _ _ _ (P.entry_contact f r g h) l x

/-- Move an actual annihilating equation to a sum of measured hits. -/
theorem observe_ward (g h : X) (ω : E →ₗ[R] F)
    (hw : ∀ x, ω (P.equation g h x) = 0) (l : List I) (x : E) :
    ω (P.observe f r n (P.equation g h x) l) =
      mark (P.hit f r g h) (fun k => ω (P.observe f r n x k)) l := by
  simp only [observe_measured]
  exact measured_ward _ _ _ _ (P.entry_contact f r g h) ω hw l x

/-- An ordered list of equations acting by graded commutators on this
single measurement. The right hand side is the full ordered contact. -/
theorem observe_commutators (g h : J → X) (p : List J) (x : E) (l : List I) :
    commutators (fun j => P.equation (g j) (h j)) (P.observe f r n) p x l =
      tower (fun j => P.hit f r (g j) (h j)) (P.observe f r n x) p l := by
  apply commutators_eq
  intro j y k
  rw [outside, grade_pow R]
  exact P.observe_pass f r n _ _ _ _

theorem observe_exhausted (g h : J → X) (p : List J) (x : E) (l : List I)
    (hshort : l.length < p.length) :
    commutators (fun j => P.equation (g j) (h j)) (P.observe f r n) p x l = 0 := by
  rw [observe_commutators, tower_short _ _ _ _ hshort]

#print axioms XuGap.Measured.Frame.ordered
#print axioms XuGap.Measured.Frame.observe
#print axioms XuGap.Measured.Frame.ordered_packet
#print axioms XuGap.Measured.Frame.observe_measured
#print axioms XuGap.Measured.Frame.observe_empty
#print axioms XuGap.Measured.Frame.observe_two
#print axioms XuGap.Measured.Frame.product
#print axioms XuGap.Measured.Frame.undo
#print axioms XuGap.Measured.Frame.inverse_first
#print axioms XuGap.Measured.Frame.inverse_last
#print axioms XuGap.Measured.Frame.observe_pass
#print axioms XuGap.Measured.Frame.observe_ward
#print axioms XuGap.Measured.Frame.observe_commutators
#print axioms XuGap.Measured.Frame.observe_exhausted

end XuGap.Measured.Frame
