import ChargeLimit.ResponseReversal

/-! A genuine free-link translation over every three-color coarse path. Its based velocity is the minimizing rooted lift. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Model
open Tree (Tangent)
open Forest (optimum)
open Laplace (point Ambient)
open Haar (Edge)
variable {P : ℝ → GaugeField N} {A : Tree.Links N} {D : Tree.Links (N*2)}

def vector (A : Tree.Links N) (e : Edge N) : Tree.Vec := fun a => A a e.2 e.1

lemma on_branch (A : Tree.Links N) (p : TreeHaar.Child N) :
    vector (optimum N A) (TreeHaar.branch N p) = 0 := by
  obtain ⟨x,b,i,h,he⟩ := TreeHaar.child p
  rw [he]
  exact funext fun a => Forest.optimum_slice A a x b i h

lemma on_crossing (A : Tree.Links N) (e : Edge N) :
    vector (optimum N A) (Haar.straight N e) = vector A e := by
  obtain ⟨p,hp⟩ := TreeHaar.first e.1 e.2
  have he := on_branch A p
  rw [hp] at he
  funext a
  have h := congrFun (congrFun (congrFun (Forest.optimum_project A) a) e.2) e.1
  rw [Tree.block,Whitney.down_formula] at h
  have h0 : optimum N A a e.2 (fineSite e.1) = 0 := congrFun he a
  rw [h0,zero_add] at h
  exact h

def shift (A : Tree.Links N) (t : ℝ) : Space N :=
  fun e => Tree.lift (optimum N A) t e.val

def path (P : ℝ → GaugeField N) (A : Tree.Links N) (t : ℝ) := fill (P t) (shift A t)

lemma start (A : Tree.Links N) : shift A 0 = 1 := by
  funext e
  exact (Tree.realize (vector (optimum N A) e.val)).initial

lemma tangent_edge (k : Tangent P A) (e : Edge (N*2)) :
    Tree.Path (fun t => path P A t e) (vector (optimum N A) e) := by
  rcases TreeHaar.cases_edge e with ⟨p,rfl⟩ | ⟨e,rfl⟩ | ⟨e,rfl⟩
  · simp only [path,TreeHaar.branch_fill,on_branch]
    refine ⟨rfl,fun i j => ?_⟩
    simpa [Tree.gen] using hasDerivAt_const (0:ℝ) ((1:SU2).val i j)
  · simp only [path,TreeHaar.last,on_crossing]
    exact k e.1 e.2
  simp only [path,TreeHaar.free]
  exact (Tree.lifted (optimum N A)) e.val.1 e.val.2

theorem velocity (k : Tangent P A) : Tangent (path P A) (optimum N A) :=
  fun x i => tangent_edge k (x,i)

theorem path_cost (k : Tangent P A) :
    Tendsto (fun t => action (P t) (shift A t) / t^2)
      (𝓝[≠] 0) (𝓝 (Tree.effective A / 16)) := by
  have h := (velocity k).cost
  rw [Tree.HasCost,Forest.optimum_energy] at h
  have he := h.div_const 4
  rw [show Tree.effective A / 4 / 4 = Tree.effective A / 16 by ring] at he
  exact he.congr' (Eventually.of_forall fun t => by simp only [Tree.wilson,path,Laplace.action]; ring)

end Model

end ChargeLimit.Thermal
