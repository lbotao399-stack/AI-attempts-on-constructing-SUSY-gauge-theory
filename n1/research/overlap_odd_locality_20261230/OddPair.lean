import OddMix
import OddFaces

/-!
# Two independent cone translations and their convex hulls
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace OddLocal
variable {T : Theory}

open GoT.Deriv CurrentBalance Set

theorem both (s : Seed T) (d : Data T) (V W : T.L)
    (p : T.par V = -V) (q : T.par W = -W) {u x y : E4} {f g : Test}
    (h : Faces u f g) (a : Cone u x) (b : Cone (-u) y) :
    pair T V W (tr x f) (tr y g) = pair T V W f g := by
  have l : Faces u (tr x f) g := by simpa using faces_left h a zero_le_one
  rw [slide_right s d V W (tr x f) g p q y
    (fun _ hr => faces_space (faces_right l b hr.1))]
  rw [exchange,exchange T V W f g]
  have k : Cone (- -u) x := by rwa [neg_neg]
  exact slide_right s d W V g f q p x
    (fun _ hr => faces_space (faces_right (swap_faces h) k hr.1))

def right (T : Theory) (V W : T.L) (f : Test) : Test →ₗ[ℂ] Module.End ℂ T.U.smooth where
  toFun g := pair T V W f g
  map_add' := by
    intro f' g'
    simp only [pair,map_add,mul_add,add_mul]
    abel
  map_smul' := by
    intro a g
    simp only [pair,map_smul, RingHom.id_apply, smul_mul_assoc, mul_smul_comm, smul_add]

theorem on_mix (s : Seed T) (d : Data T) (V W : T.L)
    (p : T.par V = -V) (q : T.par W = -W) {u : E4} {f g : Test}
    (h : Faces u f g) (f' g' : Test) (a : f' ∈ mix f {x | Cone u x})
    (b : g' ∈ mix g {y | Cone (-u) y}) :
    pair T V W f' g' = pair T V W f g := by
  rw [exchange]
  refine flat_mix (right T W V g') (pair T V W f g) ?_ _ a
  intro x hx
  change pair T W V g' (tr x f) = _
  rw [exchange]
  exact flat_mix (right T V W (tr x f)) _ (fun y hy => both s d V W p q h hx hy) _ b

#print axioms OddLocal.both
#print axioms OddLocal.right
#print axioms OddLocal.on_mix
end OddLocal
