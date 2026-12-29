import XuGap.WardFusion
import XuGap.WardPositions

/-!
# Signed contraction and subtraction at arbitrary ordered incidences

Each letter is an occurrence. In particular the two ends of an already
designated line cannot appear again in a complementary contact. The
singleton operators need not commute and there is no CAR premise on them.
-/

noncomputable section
open scoped BigOperators
namespace XuGap.Measured.Window

variable {I R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]

def pairs (a : I → I → R) (l : List I) : R :=
  packet (fun _ => (0 : R →ₗ[R] R)) a l 1

theorem pairs_empty (a : I → I → R) : pairs a [] = 1 :=
  packet_empty _ _ _

theorem pairs_cons (a : I → I → R) (i : I) (l : List I) :
    pairs a (i :: l) = mark (a i) (pairs a) l := by
  unfold pairs
  rw [packet_cons, LinearMap.zero_apply, zero_add]

theorem pairs_expand (a : I → I → R) (i : I) (l : List I) :
    pairs a (i :: l) = ∑ j : Fin l.length,
      (-1 : R)^j.val * a i (l.get j) * pairs a (l.eraseIdx j.val) := by
  rw [pairs_cons, mark_positions]
  rfl

theorem scalar_action (a : I → I → R) (x : E) (l : List I) :
    packet (fun _ => (0 : E →ₗ[R] E)) a l x = pairs a l • x := by
  induction l using (measure (@List.length I)).wf.induction with
  | h l ih =>
    cases l with
    | nil => rw [packet_empty, pairs_empty, one_smul]
    | cons i l =>
      rw [packet_cons, LinearMap.zero_apply, zero_add, pairs_cons]
      let σ : R →ₗ[R] E := {
        toFun := fun r => r • x
        map_add' := fun r s => add_smul r s x
        map_smul' := fun c r => mul_smul c r x }
      change _ = σ _
      rw [mark_map]
      exact mark_local _ l fun k hk =>
        ih k (show k.length < (i :: l).length by simp; omega)

variable (T : I → E →ₗ[R] E) (b a : I → I → R)

/-- Multiply by an arbitrary signed two-leg exponential on the left.
No assumption on repeated arguments, their heights or their contact. -/
theorem change_pairs (x : E) (l : List I) :
    shuffle (packet (fun _ => (0 : E →ₗ[R] E)) a) (fun k => packet T b k x) l =
      packet T (fun i j => b i j + a i j) l x := by
  have h (i j : I) (y : E) : T i ((0 : E →ₗ[R] E) y) =
      (0 : R) • y - (0 : E →ₗ[R] E) (T i y) := by simp
  simpa only [zero_add, add_zero, sub_zero, add_comm] using
    (packet_product (fun _ => (0 : E →ₗ[R] E)) T a b (fun _ _ => (0 : R)) h x l)

/-- The actual uncut complement is used on each summand. -/
theorem lower (x : E) (l : List I) :
    packet T (fun i j => b i j - a i j) l x =
      shuffle (packet (fun _ => (0 : E →ₗ[R] E)) (fun i j => -a i j))
        (fun k => packet T b k x) l := by
  rw [change_pairs]
  simp only [sub_eq_add_neg]

theorem upper (x : E) (l : List I) :
    shuffle (packet (fun _ => (0 : E →ₗ[R] E)) a)
        (fun k => packet T (fun i j => b i j - a i j) k x) l = packet T b l x := by
  rw [change_pairs]
  simp only [sub_add_cancel]

#print axioms XuGap.Measured.Window.pairs
#print axioms XuGap.Measured.Window.pairs_empty
#print axioms XuGap.Measured.Window.pairs_cons
#print axioms XuGap.Measured.Window.pairs_expand
#print axioms XuGap.Measured.Window.scalar_action
#print axioms XuGap.Measured.Window.change_pairs
#print axioms XuGap.Measured.Window.lower
#print axioms XuGap.Measured.Window.upper

end XuGap.Measured.Window
