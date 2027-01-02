import ActualSamePredictorPatchGeometryJan02

/-! True equal-cardinality finite pair/sample averages under the
same literal patch geometry equivalence. No averaging over two
different patch radii. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators

variable {A B C R:Type} [Fintype A][Fintype B][Fintype C]
variable [Field R]

def actualSamePatchNormalizedPair (f:A→A→C→R):R :=
  (∑ x:A,∑ y:A,∑ o:C,f x y o)/
    ((Fintype.card A:R)^2 * (Fintype.card C:R))

theorem actualSamePatchNormalizedPair_eq (e:A≃B) (f:A→A→C→R)(g:B→B→C→R)
    (h:∀x y o,f x y o=g (e x) (e y) o):
    actualSamePatchNormalizedPair f=actualSamePatchNormalizedPair g := by
  unfold actualSamePatchNormalizedPair
  rw [Fintype.card_congr e]
  congr 1
  simp_rw [h]
  apply Fintype.sum_equiv e
  intro x
  apply Fintype.sum_equiv e
  intro y
  rfl

/-- Root-normalized frame tangent: the row mean and root mean
use the exact same physical normalized all-label pair roster. -/
def actualSamePatchRootedMean (root x:A)(f:A→A→C→R):R :=
  -(∑ y:A,∑ o:C,f x y o)/((Fintype.card A:R)*(Fintype.card C:R))+
    (∑ y:A,∑ o:C,f root y o)/((Fintype.card A:R)*(Fintype.card C:R))

theorem actualSamePatchRootedMean_eq (e:A≃B) (root x:A)
    (f:A→A→C→R)(g:B→B→C→R)
    (h:∀x y o,f x y o=g (e x) (e y) o):
    actualSamePatchRootedMean root x f=actualSamePatchRootedMean (e root) (e x) g := by
  unfold actualSamePatchRootedMean
  rw [Fintype.card_congr e]
  have h1:(∑y:A,∑o:C,f x y o)=∑y:B,∑o:C,g (e x) y o:=by
    apply Fintype.sum_equiv e
    intro y
    simp_rw [h]
  have h2:(∑y:A,∑o:C,f root y o)=∑y:B,∑o:C,g (e root) y o:=by
    apply Fintype.sum_equiv e
    intro y
    simp_rw [h]
  rw [h1,h2]

/-- Actual draw labels are left untouched, including repeated
members. Equal actual member references imply equal sample mean,
not a uniform average over the set of distinct sampled points. -/
theorem actualSamePatchSampleMean_eq {D:Type}[Fintype D]
    (m:D→A)(m':D→B)(e:A≃B)(h:∀d,e (m d)=m' d)
    (u:A→R)(v:B→R)(hu:∀x,u x=v (e x)):
    (∑d:D,u (m d))/(Fintype.card D:R)=
      (∑d:D,v (m' d))/(Fintype.card D:R):=by
  simp_rw [hu,h]

end Step17Source.Occupied.Marked
end
#print axioms Step17Source.Occupied.Marked.actualSamePatchNormalizedPair_eq
#print axioms Step17Source.Occupied.Marked.actualSamePatchRootedMean_eq
#print axioms Step17Source.Occupied.Marked.actualSamePatchSampleMean_eq
