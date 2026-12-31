import OriginalActualSelectedGramWindowBinding851

/-! Exact coefficient-level global color sign covariance of the
literal selected Gram. Physical actual row source supplies the
same-row/column sign relation; no branch switching or f dependence.
Same actual full mask, identity completion unchanged. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851
open scoped BigOperators
variable {I G R:Type}[Fintype G][DecidableEq G][Fintype R]

theorem actualFirstSelectedGramColorSign432
    (w:Windows I G)(A B:Rows G R)(sR:R→ℝ)(sG:G→ℝ)
    (hR:∀r,sR r*sR r=1)(hG:∀q,sG q*sG q=1)
    (hrow:∀r q,w.coeff B r q=sR r*sG q*w.coeff A r q)
    (i j:G):
    fullSelectedGram w B i j=
      sG i*sG j*fullSelectedGram w A i j:=by
  classical
  unfold fullSelectedGram
  have hs:(∑r:R,w.coeff B r i*w.coeff B r j)=
      sG i*sG j*(∑r:R,w.coeff A r i*w.coeff A r j):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [hrow,hrow]
    calc
      _=(sR r*sR r)*(sG i*sG j*(w.coeff A r i*w.coeff A r j)):=by ring
      _=_:=by rw [hR,one_mul]
  rw [hs,mul_add]
  by_cases h:i∉w.active ∧ i=j
  · obtain ⟨hi,rfl⟩:=h
    simp [hi,hG]
  · simp [h]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstSelectedGramColorSign432
