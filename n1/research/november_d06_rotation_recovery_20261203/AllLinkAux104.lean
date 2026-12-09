import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace D06Aux104
structure Q4 (R : Type*) where
  w : R
  x : R
  y : R
  z : R
variable {R : Type*} [CommRing R]
def dot (p q : Q4 R) : R := p.w*q.w+p.x*q.x+p.y*q.y+p.z*q.z
def conj (p : Q4 R) : Q4 R := ⟨p.w,-p.x,-p.y,-p.z⟩
def mul (p q : Q4 R) : Q4 R :=
  ⟨p.w*q.w-p.x*q.x-p.y*q.y-p.z*q.z, p.w*q.x+p.x*q.w+p.y*q.z-p.z*q.y,
   p.w*q.y-p.x*q.z+p.y*q.w+p.z*q.x,p.w*q.z+p.x*q.y-p.y*q.x+p.z*q.w⟩
def add (p q : Q4 R) : Q4 R := ⟨p.w+q.w,p.x+q.x,p.y+q.y,p.z+q.z⟩
def smul (r : R) (p : Q4 R) : Q4 R := ⟨r*p.w,r*p.x,r*p.y,r*p.z⟩

theorem moveRight (Q U V : Q4 R) : dot U (mul Q (conj V)) = dot Q (mul U V) := by
  dsimp [dot,mul,conj]; ring
theorem secondLeg (T Q V : Q4 R) : dot T (mul Q (conj V)) = dot (mul (conj T) Q) V := by
  dsimp [dot,mul,conj]; ring
theorem firstSquare (U V : Q4 R) :
    dot (add U V) (add U V)-dot U U-dot V V=2*dot U V := by
  dsimp [dot,add]; ring
theorem secondSquare (Q U V : Q4 R) (c d : R) :
    dot (add (smul c U) (smul d (mul Q (conj V))))
        (add (smul c U) (smul d (mul Q (conj V))))
     = c^2 * dot U U + d^2 * dot Q Q * dot V V + 2*c*d*dot Q (mul U V) := by
  dsimp [dot,mul,conj,add,smul]; ring
theorem starBounds :
    (3:ℚ)*(12^2-6-4*12)+3*(-6-4*6/12)=246 ∧
    (3:ℚ)*(12^2+6+4*12)+3*((12+6/12+4)*6/12)<700 ∧ (8:ℚ)-4*8= -24 := by norm_num
#print axioms moveRight
#print axioms secondLeg
#print axioms firstSquare
#print axioms secondSquare
#print axioms starBounds
end D06Aux104
