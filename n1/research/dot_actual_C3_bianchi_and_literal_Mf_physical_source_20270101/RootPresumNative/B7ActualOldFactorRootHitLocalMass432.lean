import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Root-hit factor entry mass from true complete physical
packet localization at one or both endpoints. Geometry is a
real source receipt; row cap alone never implies locality. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators
noncomputable section
variable {I:Type}[Fintype I][DecidableEq I]

theorem actualOldFactorRootHitLocalMass432
    (K:I→I→ℝ)(hit:I→I→Prop)[DecidableRel hit]
    (X:Finset I)(r c:ℝ)
    (hn:∀i j,0≤K i j)
    (hr:∀i,(∑j:I,K i j)≤r)
    (hc:∀j,(∑i:I,K i j)≤c)
    (hGeom:∀i j,hit i j→K i j≠0→i∈X∨j∈X):
    (∑i:I,∑j:I,if hit i j then K i j else 0)≤(X.card:ℝ)*(r+c):=by
  calc
    _≤∑i:I,∑j:I,((if i∈X then K i j else 0)+(if j∈X then K i j else 0)):=by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      by_cases hh:hit i j
      · by_cases hz:K i j=0
        · simp [hz]
        · rcases hGeom i j hh hz with hi|hj
          · simp [hh,hi]; split <;> linarith [hn i j]
          · simp [hh,hj]; split <;> linarith [hn i j]
      · simp [hh]
        split <;> split <;> linarith [hn i j]
    _=(∑i∈X,∑j:I,K i j)+(∑j∈X,∑i:I,K i j):=by
      simp only [Finset.sum_add_distrib]
      have h (F:I→I→ℝ):
          (∑i:I,∑j:I,if i∈X then F i j else 0)=∑i∈X,∑j:I,F i j:=by
        calc
          _=∑i:I,if i∈X then ∑j:I,F i j else 0:=by
            apply Finset.sum_congr rfl
            intro i _
            by_cases hi:i∈X <;> simp [hi]
          _=_:=by rw [←Finset.sum_filter];simp
      rw [h K]
      rw [Finset.sum_comm (f:=fun i j=>if j∈X then K i j else 0)]
      exact congrArg (fun v=> (∑i∈X,∑j:I,K i j)+v) (h (fun i j=>K j i))
    _≤(∑_i∈X,r)+(∑_j∈X,c):=
      add_le_add (Finset.sum_le_sum fun i _=>hr i) (Finset.sum_le_sum fun j _=>hc j)
    _=_:=by simp [mul_add,nsmul_eq_mul]

end
end Step17Source.Occupied.Marked
