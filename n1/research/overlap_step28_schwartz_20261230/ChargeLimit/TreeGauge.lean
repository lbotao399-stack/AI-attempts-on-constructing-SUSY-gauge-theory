import ChargeLimit.TreeAxes
import ChargeLimit.WhitneyDown

/-! All flat based gauge curves and the actual two-link map in physical normalization. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tree
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {a b : Fin 3}

open Whitney (Sites Edges Faces curl down diff)

abbrev Links (N : ℕ+) := Fin 3 → Edges N

def Tangent (U : ℝ → GaugeField N) (A : Links N) :=
  ∀ x i, Path (fun t => U t (x,i)) (fun a => A a i x)

def smooth (U : ℝ → GaugeField N) := ∀ x i, SmoothAt (fun t => U t (x,i))

variable {U : ℝ → GaugeField N} {A B : Links N} {u : ℝ → GaugeField (N*2)} {D : Links (N*2)}

lemma Tangent.cold (h : Tangent U A) : U 0 = 1 := by
  funext ⟨x,i⟩
  exact (h x i).initial

lemma Tangent.unique (h : Tangent U A) (k : Tangent U B) : A = B := by
  funext a i x
  exact congrFun (Tree.unique (h x i) (k x i)) a

theorem smooth_iff : smooth U ↔ ∃! A, Tangent U A := by
  constructor
  · intro h
    choose v hv using fun x i => (coordinates_iff.mp (h x i)).exists
    have ht : Tangent U (fun a i x => v x i a) := hv
    exact ⟨_,ht,fun _ k => k.unique ht⟩
  rintro ⟨A,h,_⟩ x i
  exact ⟨(h x i).initial,fun s t => ((h x i).entries s t).differentiableAt⟩

def lift (A : Links N) (t : ℝ) : GaugeField N :=
  fun e => chart (fun a => A a e.2 e.1) t

theorem lifted (A : Links N) : Tangent (lift A) A := fun _ _ => realize _

def block (D : Links (N*2)) : Links N := fun a => down (D a)

theorem Tangent.push (h : Tangent u D) :
    Tangent (fun t => fermionLinks (u t)) (block D) := by
  intro x i
  simp only [block,Whitney.down_formula]
  exact combine (h (fineSite x) i) (h (fineSite x + unitStep i) i)

theorem Tangent.plaquette (h : Tangent U A) (x : Sites N) (i j : Fin 4) :
    Path (fun t => Paper.plaquette (U t) x i j) (fun a => curl (A a) i j x) := by
  have he := combine (combine (h x i) (h (x+unitStep i) j))
    (reverse (combine (h x j) (h (x+unitStep j) i)))
  apply Eq.mp _ he
  congr 1
  funext a
  simp only [Whitney.delta,Pi.add_apply,Pi.neg_apply]
  ring

end ChargeLimit.Tree
