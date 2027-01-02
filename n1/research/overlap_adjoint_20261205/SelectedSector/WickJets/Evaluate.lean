import WickJets.Arbitrary

/-! Recover a path matrix at every held parameter. The signed values move, while all lengths, bounds and two-sided unsigned prices stay fixed. -/
namespace XuGap.WickJets
noncomputable section
open scoped BigOperators

open GroupedPaths
variable {Ω I Y : Type} [MeasurableSpace Ω]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E} {K : ℕ} {D α β : ℝ}
variable {J L : Type} {A B : Paths Ω α I J} {C : Paths Ω α J L}
variable {P : Entry Ω α} (V : Walk P K u D) (a : E)

def Walk.evaluate : Entry Ω α where
  Path := P.Path
  value z p := V.value z p a
  length := P.length
  bound := P.bound
  len := P.len
  nn := P.nn
  controls z p := (V.bound z p a).value
  finite := P.finite

theorem Walk.center : V.evaluate u = P := by
  have eq : (fun z p => V.value z p u) = P.value :=
    funext fun z => funext fun p => V.original z p
  unfold Walk.evaluate
  cases P
  congr 1

variable (T : Walks A K u D)

def Walks.evaluate : Paths Ω α I J := ⟨fun i j => (T i j).evaluate a⟩

theorem Walks.center : T.evaluate u = A := by
  have eq : (fun i j => (T i j).evaluate u) = A.get :=
    funext fun i => funext fun j => (T i j).center
  unfold Walks.evaluate
  rw [eq]

theorem Walks.price : (T.evaluate a).price = A.price := rfl

theorem Walks.both [Fintype I] [Fintype J] {q : ℝ} (h : A.both q) :
    (T.evaluate a).both q := h

theorem Walks.mul_at [Fintype J] (W : Walks C K u D) :
    (T.mul W).evaluate a = (T.evaluate a).mul (W.evaluate a) := rfl

theorem Walks.add_at (W : Walks B K u D) :
    (T.add W).evaluate a = (T.evaluate a).add (W.evaluate a) := by
  unfold Walks.evaluate
  congr 1
  funext i j
  simp only [Walks.add,Walk.evaluate,Walk.combine,Paths.add,Entry.combine]
  congr 1
  funext z p
  cases p <;> rfl

theorem Walks.adjoint_at : T.adjoint.evaluate a = (T.evaluate a).adjoint := rfl

theorem Walks.scale_at (c : ℂ) : (T.scale c).evaluate a = (T.evaluate a).scale c := rfl

end
end XuGap.WickJets
#print axioms XuGap.WickJets.Walk.evaluate
#print axioms XuGap.WickJets.Walk.center
#print axioms XuGap.WickJets.Walks.evaluate
#print axioms XuGap.WickJets.Walks.center
#print axioms XuGap.WickJets.Walks.price
#print axioms XuGap.WickJets.Walks.both
#print axioms XuGap.WickJets.Walks.mul_at
#print axioms XuGap.WickJets.Walks.add_at
#print axioms XuGap.WickJets.Walks.adjoint_at
#print axioms XuGap.WickJets.Walks.scale_at
