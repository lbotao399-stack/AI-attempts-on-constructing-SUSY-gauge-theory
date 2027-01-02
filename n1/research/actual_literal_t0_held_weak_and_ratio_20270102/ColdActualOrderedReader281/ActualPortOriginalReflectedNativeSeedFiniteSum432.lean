import ActualPortOriginalReflectedNativeSeedAdditiveRatio432
/-! Exact finite smeared sum of the actual native packed reflected
pair laws. One physical β/heat/mass/cut and same normalized source,
original parity/AP/scale retained per actual roster. Arbitrary literal
finite coefficients (including lattice a^(4k) smear weights);
no continuum limit or target IsMirror orientation inferred. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire YM.Lattice Matrix Finset
noncomputable section
set_option maxHeartbeats 1000000

theorem actualPortFiniteWeightedEqSum432 {ι:Type*}[Fintype ι](c:ι→ℂ){f g:ι→ℂ}
    (h:∀i,f i=g i):∑i,c i*f i=∑i,c i*g i:=by
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i]

variable {B m:Side}[LinearOrder (Tx (CSide m B) (Fin 3))]
  [LinearOrder (Tx (CSide m B) (Fin 3)⊕Tx (CSide m B) (Fin 3))]
  [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]
def actualPortOriginalReflectedNativeSeedFiniteSum432 {ι:Type*}[Fintype ι]
    (X:Sheen m B)(o:ι→Site (CSide m B))(R β rCut:ℝ)
    (i:Axis)(d:Site (CSide m B))(u mu:ℝ)(hmu: -1<mu)
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (w v:ι→List (Site (CSide m B)×ActualPortFieldLight432))
    (hw:∀j,( (w j).map Prod.fst).Nodup)(hv:∀j,((v j).map Prod.fst).Nodup)
    (hp:∀j,∀x∈w j++v j,0<((node x.1) i).val∧((node x.1) i).val<(CSide m B).val)
    (c:ι→ℂ) :=
  actualPortFiniteWeightedEqSum432 c (fun j=>
    actualPortOriginalReflectedNativeSeedAdditiveRatio432 X (o j) R β rCut i d u mu hmu Z
      (w j) (v j) (hw j) (hv j) (hp j))
end
end Paper
#print axioms Paper.actualPortFiniteWeightedEqSum432
#print axioms Paper.actualPortOriginalReflectedNativeSeedFiniteSum432
