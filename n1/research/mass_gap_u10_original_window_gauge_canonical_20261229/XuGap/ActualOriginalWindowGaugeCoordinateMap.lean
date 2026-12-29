import XuGap.ActualOriginalWindowGaugeCrossChart
namespace XuGap
noncomputable section
open Matrix
open scoped Matrix BigOperators
variable {m n r a:Type} [Fintype m] [Fintype n] [Fintype r] [Fintype a] [DecidableEq n]
/-- The literal original physical fine/coarse coordinate map from
the root chart (v,B,f) to (u,B), with u=Vv+Gf. -/
def actualWindowGaugeCoordinateMap (V:Matrix a m ℝ) (G:Matrix a r ℝ):
    Matrix (a⊕n) (m⊕(n⊕r)) ℝ:=
  fun i j=>match i,j with
    | .inl k,.inl l => V k l
    | .inl _,.inr (.inl _) => 0
    | .inl k,.inr (.inr l) => G k l
    | .inr _,.inl _ => 0
    | .inr k,.inr (.inl l) => if k=l then 1 else 0
    | .inr _,.inr (.inr _) => 0
omit [Fintype a] in
theorem actualWindowGaugeCoordinateMap_read (V:Matrix a m ℝ) (G:Matrix a r ℝ)
    (x:m⊕(n⊕r)→ℝ):
    (actualWindowGaugeCoordinateMap (n:=n) V G).mulVec x=
      Sum.elim (V.mulVec (x∘Sum.inl)+G.mulVec (x∘Sum.inr∘Sum.inr)) (x∘Sum.inr∘Sum.inl):=by
  ext i
  rcases i with k|k
  · simp [actualWindowGaugeCoordinateMap,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Function.comp_def]
  · simp [actualWindowGaugeCoordinateMap,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Function.comp_def]
omit [Fintype a] in
theorem actualWindowGaugeCoordinateMap_injective (V:Matrix a m ℝ) (G:Matrix a r ℝ)
    (hVG:Function.Injective (fun z:(m→ℝ)×(r→ℝ)=>V.mulVec z.1+G.mulVec z.2)):
    Function.Injective (actualWindowGaugeCoordinateMap (n:=n) V G).mulVec:=by
  intro x y hxy
  rw [actualWindowGaugeCoordinateMap_read,actualWindowGaugeCoordinateMap_read] at hxy
  have hu:V.mulVec (x∘Sum.inl)+G.mulVec (x∘Sum.inr∘Sum.inr)=
      V.mulVec (y∘Sum.inl)+G.mulVec (y∘Sum.inr∘Sum.inr):=by
    funext i
    exact congrFun hxy (Sum.inl i)
  have hB:x∘Sum.inr∘Sum.inl=y∘Sum.inr∘Sum.inl:=by
    funext i
    exact congrFun hxy (Sum.inr i)
  have hvf:(x∘Sum.inl,x∘Sum.inr∘Sum.inr)=(y∘Sum.inl,y∘Sum.inr∘Sum.inr):=hVG hu
  funext k
  rcases k with k|(k|k)
  · exact congrFun (congrArg Prod.fst hvf) k
  · exact congrFun hB k
  · exact congrFun (congrArg Prod.snd hvf) k
#print axioms actualWindowGaugeCoordinateMap_read
#print axioms actualWindowGaugeCoordinateMap_injective
end
end XuGap
