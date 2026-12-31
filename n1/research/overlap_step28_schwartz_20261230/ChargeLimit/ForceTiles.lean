import ChargeLimit.ForceEnvelope
import ChargeLimit.HaarIndex

/-! Disjointness of the four fine faces under every coarse square.
This parity calculation also covers the length-two fine torus. -/

noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Force
open Equation (Edge)
variable {N : ℕ+} {e : Edge (N*2)} {r : Bool} {a : Fin 3}

open Haar (Square)
variable {s : Square N} {V : GaugeField N} {U : GaugeField (N*2)}

abbrev Corner := Bool × Bool

def offset (b : Bool) (i : Fin 4) : Paper.Lattice (N*2) :=
  if b then unitStep i else 0

def foot (x : Lattice N) (i j : Fin 4) (t : Corner) :=
  fineSite x + offset t.1 i + offset t.2 j

def parity (N : ℕ+) : ZMod (N*2 : ℕ+).val →+* ZMod 2 :=
  ZMod.castHom (show 2 ∣ (N*2 : ℕ+).val from ⟨N.val,by simp [mul_comm]⟩) (ZMod 2)

lemma odd (N : ℕ+) (x : Lattice N) (i : Fin 4) :
    parity N (fineSite x i) = 1 := by
  simp only [fineSite,map_natCast]
  push_cast
  rw [show (2:ZMod 2) = 0 from rfl,zero_mul,zero_add]

lemma off (N : ℕ+) (b : Bool) {i j : Fin 4} (h : i ≠ j) :
    parity N (offset b j i) = 0 := by
  cases b
  · exact map_zero (parity N)
  change parity N ((unitStep j : Paper.Lattice (N*2)) i) = 0
  rw [unitStep,Pi.single_eq_of_ne h]
  exact map_zero (parity N)

lemma on (N : ℕ+) (b : Bool) (i : Fin 4) :
    parity N (offset b i i) = if b then 1 else 0 := by
  cases b
  · exact map_zero (parity N)
  change parity N ((unitStep i : Paper.Lattice (N*2)) i) = 1
  rw [unitStep,Pi.single_eq_same]
  exact map_one (parity N)

lemma foot_left (x : Lattice N) {i j : Fin 4} (h : i ≠ j) (t : Corner) :
    parity N (foot x i j t i) = if t.1 then 0 else 1 := by
  rcases t with ⟨b,d⟩
  rw [foot,Pi.add_apply,Pi.add_apply,map_add,map_add,odd]
  rw [off N _ h,on]
  cases b <;> cases d <;> decide

lemma foot_right (x : Lattice N) {i j : Fin 4} (h : i ≠ j) (t : Corner) :
    parity N (foot x i j t j) = if t.2 then 0 else 1 := by
  rcases t with ⟨b,d⟩
  rw [foot,Pi.add_apply,Pi.add_apply,map_add,map_add,odd]
  rw [off N _ h.symm,on]
  cases b <;> cases d <;> decide

lemma tagged {b d : Bool}
    (h : (if b then (0:ZMod 2) else 1) = (if d then 0 else 1)) : b = d := by
  cases b <;> cases d <;> simp_all

lemma separate_foot {x y : Lattice N} {i j : Fin 4} {t u : Corner} (h : i ≠ j)
    (he : foot x i j t = foot y i j u) : x = y ∧ t = u := by
  have a := congrArg (parity N) (congrFun he i)
  have b := congrArg (parity N) (congrFun he j)
  rw [foot_left x h,foot_left y h] at a
  rw [foot_right x h,foot_right y h] at b
  have et := Prod.ext (tagged a) (tagged b)
  subst u
  exact ⟨site_injective (add_right_cancel (add_right_cancel he)),rfl⟩

end ChargeLimit.Force
