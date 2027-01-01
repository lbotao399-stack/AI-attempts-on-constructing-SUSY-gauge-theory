import ChargeLimit.TreeGauge
import ChargeLimit.ForceSquare

/-! Continuous dependence of a link derivative on the background, using the actual positive left and right rotations. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tree
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {a b : Fin 3}

open Whitney (Sites Edges Faces curl down diff)
variable {U V : ℝ → GaugeField N} {A B : Links N} {u : ℝ → GaugeField (N*2)} {D : Links (N*2)}

open Equation (Edge spot)
variable {p : Force.Face N} {e : Edge N} {r : Bool}

variable {B : Type} [TopologicalSpace B] {f g : B → ℝ → SU2}

def Varies (f : B → ℝ → SU2) :=
  Continuous (fun U => (f U 0).val) ∧ ∃ X : B → Mat, Continuous X ∧
    ∀ U, HasDerivAt (fun s => (f U s).val) (X U) 0

lemma Varies.product (h : Varies f) (k : Varies g) :
    Varies (fun U t => f U t * g U t) := by
  obtain ⟨hf,X,hx,hd⟩ := h
  obtain ⟨hg,Y,hy,he⟩ := k
  exact ⟨hf.mul hg,_,(hx.mul hg).add (hf.mul hy),fun U => (hd U).mul (he U)⟩

lemma Varies.inverse (h : Varies f) : Varies (fun U t => (f U t)⁻¹) := by
  obtain ⟨hf,X,hx,hd⟩ := h
  exact ⟨hf.star,_,hx.star,fun U => (hd U).star⟩

lemma fixed (e : Edge N) : Varies (fun (U : GaugeField N) _ => U e) :=
  ⟨continuous_subtype_val.comp (continuous_apply _),fun _ => 0,continuous_const,
    fun _ => hasDerivAt_const _ _⟩

lemma axis_turn (B : Type) [TopologicalSpace B] (a : Fin 3) :
    Varies (fun (_ : B) t => Adapter.old a t) :=
  ⟨continuous_const,fun _ => (-Complex.I/2) • pauli a,continuous_const,
    fun _ => matrix_deriv (fun i j => Adapter.tangent a i j)⟩

theorem one_link (r : Bool) (e : Edge N) (a : Fin 3) (l : Edge (N*2)) :
    Varies (fun (U : GaugeField (N*2)) t => Adapter.legacy r e a t U l) := by
  by_cases h : l = spot r e
  · subst l
    cases r
    · simp only [Adapter.outgoing,Function.update_self]
      exact (axis_turn _ a).product (fixed _)
    simp only [Adapter.incoming,Function.update_self]
    exact (fixed _).product (axis_turn _ a)
  simp only [Adapter.legacy,Equation.flow,Equation.untouched h]
  exact fixed l

theorem turning (r : Bool) (e : Edge N) (a : Fin 3) (p : Force.Face N) :
    Varies (fun (U : GaugeField (N*2)) t => Force.loop p (Adapter.legacy r e a t U)) :=
  ((one_link r e a _).product (one_link r e a _)).product
    ((one_link r e a _).product (one_link r e a _)).inverse

end ChargeLimit.Tree
