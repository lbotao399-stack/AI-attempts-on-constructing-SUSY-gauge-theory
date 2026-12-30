import XuGap.ForwardSelect

/-!
# Endpoints of the signed lattice transporter

The reverse instruction uses the very same stored positive link and
crossing bit. A route that is only a list of links does not by itself
imply the endpoint transformation law.
-/

noncomputable section
open XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.Forward

variable {k : ℕ}

def flip (a : Link k × Bool) : Link k × Bool := (a.1,!a.2)

def reverseRoute (p : Route k) : Route k := p.reverse.map flip

theorem crossing_square (e : Link k) : crossing e * crossing e = 1 := by
  unfold crossing
  split <;> simp

theorem seam_join (p q : Route k) : seam (p ++ q) = seam p * seam q := by
  simp [seam]

theorem holonomy_join (p q : Route k) (U : Config k) :
    holonomy (p ++ q) U = holonomy p U * holonomy q U := by
  simp [holonomy]

theorem seam_square (p : Route k) : seam p * seam p = 1 := by
  induction p with
  | nil => simp [seam]
  | cons a p ih =>
    change crossing a.1 * seam p * (crossing a.1 * seam p) = 1
    rw [mul_mul_mul_comm,crossing_square,ih,mul_one]

theorem seam_flip (p : Route k) : seam (reverseRoute p) = seam p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [show reverseRoute (a :: p) = reverseRoute p ++ [flip a] by
      simp [reverseRoute],seam_join,ih]
    simp [seam,flip,mul_comm]

theorem holonomy_flip (p : Route k) (U : Config k) :
    holonomy (reverseRoute p) U = (holonomy p U)⁻¹ := by
  induction p with
  | nil => simp [reverseRoute,holonomy]
  | cons a p ih =>
    rw [show reverseRoute (a :: p) = reverseRoute p ++ [flip a] by
      simp [reverseRoute],holonomy_join,ih]
    obtain ⟨e,b⟩ := a
    cases b <;> simp [flip,holonomy,mul_inv_rev]

variable [NeZero k]

def rotate (g : Site k → SU2) (U : Config k) : Config k :=
  fun e => g e.1 * U e * (g (advance e.1 e.2))⁻¹

inductive Walk : Site k → Site k → Route k → Prop where
  | stay (x : Site k) : Walk x x []
  | forward (e : Link k) {z : Site k} {p : Route k}
      (h : Walk (advance e.1 e.2) z p) : Walk e.1 z ((e,false) :: p)
  | backward (e : Link k) {z : Site k} {p : Route k}
      (h : Walk e.1 z p) : Walk (advance e.1 e.2) z ((e,true) :: p)

variable {x y z : Site k} {p q : Route k}

theorem Walk.join (h : Walk x y p) (h' : Walk y z q) : Walk x z (p ++ q) := by
  induction h with
  | stay => exact h'
  | forward e _ ih => exact Walk.forward e (ih h')
  | backward e _ ih => exact Walk.backward e (ih h')

theorem Walk.back (h : Walk x y p) : Walk y x (reverseRoute p) := by
  induction h with
  | stay a => exact Walk.stay a
  | forward e _ ih =>
    simpa only [reverseRoute,List.reverse_cons,List.map_append,List.map_singleton,flip] using
      ih.join (Walk.backward e (Walk.stay _))
  | backward e _ ih =>
    simpa only [reverseRoute,List.reverse_cons,List.map_append,List.map_singleton,flip] using
      ih.join (Walk.forward e (Walk.stay _))

theorem Walk.gauge (h : Walk x y p) (g : Site k → SU2) (U : Config k) :
    holonomy p (rotate g U) = g x * holonomy p U * (g y)⁻¹ := by
  induction h with
  | stay => simp [holonomy]
  | @forward e z p _ ih =>
    change rotate g U e * holonomy p (rotate g U) = g e.1 * (U e * holonomy p U) * (g z)⁻¹
    rw [ih]
    simp [rotate,mul_assoc]
  | @backward e z p _ ih =>
    change (rotate g U e)⁻¹ * holonomy p (rotate g U) =
      g (advance e.1 e.2) * ((U e)⁻¹ * holonomy p U) * (g z)⁻¹
    rw [ih]
    simp [rotate,mul_inv_rev,mul_assoc]

#print axioms XuGap.Forward.flip
#print axioms XuGap.Forward.reverseRoute
#print axioms XuGap.Forward.crossing_square
#print axioms XuGap.Forward.seam_join
#print axioms XuGap.Forward.holonomy_join
#print axioms XuGap.Forward.seam_square
#print axioms XuGap.Forward.seam_flip
#print axioms XuGap.Forward.holonomy_flip
#print axioms XuGap.Forward.rotate
#print axioms XuGap.Forward.Walk
#print axioms XuGap.Forward.Walk.join
#print axioms XuGap.Forward.Walk.back
#print axioms XuGap.Forward.Walk.gauge

end XuGap.Forward
