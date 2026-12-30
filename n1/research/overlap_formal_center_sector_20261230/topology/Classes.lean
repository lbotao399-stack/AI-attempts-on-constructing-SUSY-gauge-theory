import Cubical
import Flat
import Flux

/- Source pin for Flux.lean and compilation instructions in README.md. -/
set_option autoImplicit false
namespace Torus
open TorusFlat (Label parity)
variable {n : Nat}

def pack (p : Axis → Axis → Bool) : Label :=
  ⟨p 0 1, p 0 2, p 0 3, p 1 2, p 1 3, p 2 3⟩
def expand (b : Label) : Axis → Axis → Bool
  | 0,1 | 1,0 => b.a
  | 0,2 | 2,0 => b.b
  | 0,3 | 3,0 => b.c
  | 1,2 | 2,1 => b.d
  | 1,3 | 3,1 => b.e
  | 2,3 | 3,2 => b.f
  | _,_ => false

theorem axisCases (i : Axis) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 :=
  (by decide : ∀ j : Axis, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i

def label (B : Face n) : Label := pack (periods B)
def representative (b : Label) : Face n := sheets (expand b)

theorem offPanel (i j k : Axis) (a : i ≠ j) (b : i ≠ k) (v : Bool) (x : X n) :
    D i (panel j k v) x = false := by
  simp [D,panel,go,Ne.symm a,Ne.symm b]

theorem ofSymmetric {b : Axis → Axis → Bool} (d : ∀ i, b i i = false)
    (s : ∀ i j, b i j = b j i) : Closed (sheets (n:=n) b) := by
  have sy (i j : Axis) : sheets (n:=n) b i j = sheets b j i := by
    funext x; simp only [sheets,panel,s i j]; rw [Bool.and_comm (last (x i))]
  have dg (i : Axis) (x : X n) : sheets b i i x = false := by simp [sheets,panel,d]
  refine ⟨dg,sy,?_⟩
  intro i j k x
  by_cases a : i = j
  · subst j; simp [D,dg]
  by_cases c : i = k
  · subst k; rw [sy j i]; simp [D,dg]
  by_cases e : j = k
  · subst k; simp [D,dg]
  unfold sheets
  rw [offPanel i j k a c, offPanel j i k (Ne.symm a) e,
      offPanel k i j (Ne.symm c) (Ne.symm e)]
  rfl

theorem representativeClosed (b : Label) : Closed (representative (n:=n) b) := by
  apply ofSymmetric
  · intro i; rcases axisCases i with rfl|rfl|rfl|rfl <;> rfl
  · intro i j
    rcases axisCases i with rfl|rfl|rfl|rfl <;>
      rcases axisCases j with rfl|rfl|rfl|rfl <;> rfl

theorem recover (b : Label) : label (representative (n:=n) b) = b := by
  have r (i j : Axis) (h : i ≠ j) :
      periods (representative (n:=n) b) i j = expand b i j := panelFlux _ _ h _ _
  unfold label pack
  rw [r 0 1 (by decide),r 0 2 (by decide),r 0 3 (by decide),
      r 1 2 (by decide),r 1 3 (by decide),r 2 3 (by decide)]
  rfl

theorem ordered {B : Face n} (h : Closed B) : expand (label B) = periods B := by
  obtain ⟨a,ha⟩ := reduceClosed h
  have hs : Closed (sheets (n:=n) (periods B)) := ha ▸ changeClosed h a
  have sy (i j : Axis) : periods B i j = periods B j i := by
    have e := congrFun (hs.symm i j) (corner n)
    simpa [sheets,panel,last,corner] using e
  have dg (i : Axis) : periods B i i = false := by
    simp [periods,flux,h.diag,S,total,zeros]
  funext i j
  rcases axisCases i with rfl|rfl|rfl|rfl <;>
    rcases axisCases j with rfl|rfl|rfl|rfl <;>
      first | rfl | exact (dg _).symm | exact sy _ _

theorem sameClass {B C : Face n} (h : Closed B) (g : Closed C) :
    (∃ a, shift B a = C) ↔ label B = label C := by
  rw [classify h g]
  exact ⟨congrArg pack,fun e => by rw [← ordered h, ← ordered g,e]⟩

theorem normalForm {B : Face n} (h : Closed B) :
    ∃ a, shift B a = representative (label B) := by
  apply (sameClass h (representativeClosed _)).mpr; rw [recover]

theorem preservesParity (B : Face n) (a : Edge n) :
    parity (label (shift B a)) = parity (label B) := by
  simp only [label,pack,periods,changeFlux]

/-- Equal parity does not suffice. The two sectors here can both have
    a strictly positive massless partition. -/
theorem separateEven (n : Nat) :
    let B := representative (n:=n) TorusFlat.trivial
    let C := representative (n:=n) ⟨true,false,false,false,false,false⟩
    parity (label B) = parity (label C) ∧ ¬ ∃ a, shift B a = C := by
  dsimp only
  rw [sameClass (representativeClosed _) (representativeClosed _),recover,recover]
  decide

/-- Input exactly in the pair-count convention of D11 Flux.massOrder. -/
def IndexLaw (B : Face n) (p m : Nat) : Prop :=
  ∃ k : Int, 2 * (p : Int) - 2 * (m : Int) =
    4 * k + 2 * (if parity (label B) then (1 : Int) else 0)

theorem kernelOrder {B : Face n} {p m : Nat} (ind : IndexLaw B p m) (a : Edge n) :
    ∃ r : Nat, p + m = (if parity (label (shift B a)) then 1 else 0) + 2*r := by
  rw [preservesParity]
  obtain ⟨k,h⟩ := ind
  cases e : parity (label B)
  · rw [e] at h; exact CenterFlux.massOrder p m 0 k (by decide) h
  · rw [e] at h; exact CenterFlux.massOrder p m 1 k (by decide) h

theorem oddSaturation {B : Face n} {p m : Nat} (i : IndexLaw B p m)
    (h : parity (label B) = true) :
    ∃ r : Nat, 2*p + 2*m = 2 + 4*r := by
  obtain ⟨r,hr⟩ := kernelOrder i (fun _ _ => false)
  rw [preservesParity,h] at hr
  refine ⟨r,?_⟩; simp at hr; omega

end Torus
#print axioms Torus.representativeClosed
#print axioms Torus.recover
#print axioms Torus.sameClass
#print axioms Torus.normalForm
#print axioms Torus.preservesParity
#print axioms Torus.separateEven
#print axioms Torus.kernelOrder
#print axioms Torus.oddSaturation
