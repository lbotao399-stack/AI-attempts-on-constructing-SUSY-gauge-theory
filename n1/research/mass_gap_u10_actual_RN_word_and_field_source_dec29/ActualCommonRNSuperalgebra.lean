import XuGap.ActualCommonRNChargeRoster
noncomputable section
open Filter Topology Finset
open scoped InnerProductSpace
namespace XuGap
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {R:UnitResolution H}
  (P:Fin 4→ActualRNDiagonalRegister R) (Q B:Fin 2→ActualRNDiagonalRegister R)

/-- Original lower-Pauli convention on the exact bounded physical band. -/
def actualRNChargeBispinorCol (i j:Fin 2) (k:ℕ):H→L[ℂ]H:=
  if i=j then if i=0 then (P 0).col k+(P 3).col k else (P 0).col k-(P 3).col k
  else if i=0 then (P 1).col k-Complex.I•(P 2).col k else (P 1).col k+Complex.I•(P 2).col k

/-- The exact literal finite-band Pauli and charge identities are the
only algebraic input to constructing the same-domain Superalgebra. -/
structure ActualRNChargeBandLaws : Prop where
  adj : ∀ i j k (u v:H),⟪(Q i).col j (R.band j u),R.band k v⟫_ℂ=⟪R.band j u,(B i).col k (R.band k v)⟫_ℂ
  mixed: ∀ i j k (v:H), (Q i).col k ((B j).col k (R.band k v))+(B j).col k ((Q i).col k (R.band k v)) =
    (2:ℂ)•(actualRNChargeBispinorCol P i j k (R.band k v))
  qq: ∀ i j k (v:H),(Q i).col k ((Q j).col k (R.band k v))+(Q j).col k ((Q i).col k (R.band k v))=0
  bb: ∀ i j k (v:H),(B i).col k ((B j).col k (R.band k v))+(B j).col k ((B i).col k (R.band k v))=0
  commQ: ∀ μ i k (v:H),(P μ).col k ((Q i).col k (R.band k v))=(Q i).col k ((P μ).col k (R.band k v))
  commB: ∀ μ i k (v:H),(P μ).col k ((B i).col k (R.band k v))=(B i).col k ((P μ).col k (R.band k v))

variable {P Q B} (h:ActualRNChargeBandLaws P Q B)

/-- Actual same-domain SUSY algebra from exact original charge-band
laws, charge adjoints, energy commute and true spectral exhaustivity. -/
def actualRNAssembledSuperalgebra : Superalgebra R.smooth where
  dense:=R.dense
  P μ:=(P μ).act
  Q i:=(Q i).act
  bar i:=(B i).act
  adj i u v:=actualRNFieldTotal_formal R (Q i).col (B i).col (Q i).m (B i).m (Q i).K (B i).K (Q i).nonneg (B i).nonneg (Q i).bound (B i).bound (h.adj i) u v
  mixed i j:=by
    apply LinearMap.ext
    intro v
    apply actualRNSmooth_ext_band
    intro k
    simp only [LinearMap.add_apply,Module.End.mul_apply,LinearMap.smul_apply,Submodule.coe_add,Submodule.coe_smul,map_add,map_smul,ActualRNDiagonalRegister.band]
    have hb:R.band k (bispinor (fun μ=>(P μ).act) i j v)=actualRNChargeBispinorCol P i j k (R.band k v):=by
      unfold bispinor actualRNChargeBispinorCol
      split_ifs <;> simp [ActualRNDiagonalRegister.band]
    rw [hb]
    exact h.mixed i j k v
  qq i j:=by
    apply LinearMap.ext
    intro v
    apply actualRNSmooth_ext_band
    intro k
    simpa only [LinearMap.add_apply,Module.End.mul_apply,LinearMap.zero_apply,Submodule.coe_add,Submodule.coe_zero,map_add,map_zero,ActualRNDiagonalRegister.band] using h.qq i j k v
  bb i j:=by
    apply LinearMap.ext
    intro v
    apply actualRNSmooth_ext_band
    intro k
    simpa only [LinearMap.add_apply,Module.End.mul_apply,LinearMap.zero_apply,Submodule.coe_add,Submodule.coe_zero,map_add,map_zero,ActualRNDiagonalRegister.band] using h.bb i j k v
  commQ μ i:=by
    apply LinearMap.ext
    intro v
    apply actualRNSmooth_ext_band
    intro k
    simpa only [Module.End.mul_apply,ActualRNDiagonalRegister.band] using h.commQ μ i k v
  commBar μ i:=by
    apply LinearMap.ext
    intro v
    apply actualRNSmooth_ext_band
    intro k
    simpa only [Module.End.mul_apply,ActualRNDiagonalRegister.band] using h.commB μ i k v

#print axioms XuGap.actualRNAssembledSuperalgebra
end XuGap
