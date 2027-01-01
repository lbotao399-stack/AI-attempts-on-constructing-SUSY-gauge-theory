import ChargeLimit.WhitneySlice
import ChargeLimit.WhitneyLinear

/-! Moving the base of a two-link path produces a strip of two faces
plus a pure coarse gradient. The latter vanishes on taking the curl. -/
noncomputable section
open Paper
namespace ChargeLimit.Whitney
variable {N : ℕ+} {i j k : Fin 4}

variable {b c : Bit} {x y : Lattice N}

variable {A B : Edges N} {a : Edges (N*2)} {F G : Faces N} {f g : Scalar N}

variable {Z : Faces (N*2)}

def band (Z : Faces (N*2)) (z : Sites (N*2)) (k : Fin 4) : Edges N :=
  fun i => strip (Z k i) z i

theorem move (a : Edges (N*2)) (z : Sites (N*2)) (k : Fin 4) :
    downAt a (z+unitStep k) - downAt a z =
      band (curl a) z k + grad (slice (a k) z) := by
  funext i x
  simp only [downAt,along,band,strip,Pi.add_apply,Pi.sub_apply,slice,grad,diff,delta,
    site_twice]
  rw [← add_assoc (fineSite x) z (unitStep k),← add_assoc (fineSite x) z (unitStep i),
    add_right_comm (fineSite x+z) (unitStep k) (unitStep i),
    add_right_comm (fineSite x+unitStep i) (unitStep i) z,
    add_right_comm (fineSite x) (unitStep i) z]
  ring

lemma moved_curl (a : Edges (N*2)) (z : Sites (N*2)) (k : Fin 4) :
    curl (downAt a (z+unitStep k)) - curl (downAt a z) = curl (band (curl a) z k) := by
  have ha (v w : Edges N) : curl (v+w) = curl v + curl w := map_add (exterior N) v w
  rw [← curl_sub,move,ha,curl_grad,add_zero]

def flux (Z : Faces (N*2)) (z : Sites (N*2)) (i j : Fin 4) : Scalar N :=
  fun x => tile Z i j (fineSite x + z)

lemma flux_eq (a : Edges (N*2)) (z : Sites (N*2)) (i j : Fin 4) :
    flux (curl a) z i j = curl (downAt a z) i j := funext fun _ => (block _ _ _ _ _).symm

theorem bridge (a : Edges (N*2)) (z : Sites (N*2)) (i j k : Fin 4) :
    flux (curl a) (z+unitStep k) i j - flux (curl a) z i j =
      diff i (strip (curl a k j) z j) - diff j (strip (curl a k i) z i) := by
  rw [flux_eq,flux_eq]
  exact congrFun (congrFun (moved_curl a z k) i) j

end ChargeLimit.Whitney
