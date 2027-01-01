import Step05ActualThreeListContinuedWickAlternation432

/-! Universal lift of the literal same-side Wick letter action to
the actual exterior input alphabet. Different side lifts compose in
original order; no assertion of cross-side anticommutation. -/
noncomputable section
namespace XuGap.ActualWickOrderedRecords851
open CliffordAlgebra
variable {σ V:Type*}[DecidableEq σ][AddCommGroup V][Module ℂ V]
local notation "Ext" => ExteriorAlgebra ℂ V
local notation "Q0" => (0:QuadraticForm ℂ V)

def actualWickActionLinear432 (v:V)(d:Module.Dual ℂ V):Module.End ℂ Ext where
  toFun:=actualWickLetterAction432 v d
  map_add' x y:=by simp [actualWickLetterAction432,mul_add]; abel
  map_smul' a x:=by simp [actualWickLetterAction432,mul_smul_comm,smul_add]

def actualWickSideLinear432 (u:σ→V)(d:σ→Module.Dual ℂ V):
    (σ→₀ℂ)→ₗ[ℂ] Module.End ℂ Ext where
  toFun x:=actualWickActionLinear432 (Finsupp.linearCombination ℂ u x)
    (Finsupp.linearCombination ℂ d x)
  map_add' x y:=by
    ext z
    change actualWickLetterAction432 (Finsupp.linearCombination ℂ u (x+y))
      (Finsupp.linearCombination ℂ d (x+y)) z =
      actualWickLetterAction432 (Finsupp.linearCombination ℂ u x)
        (Finsupp.linearCombination ℂ d x) z+
      actualWickLetterAction432 (Finsupp.linearCombination ℂ u y)
        (Finsupp.linearCombination ℂ d y) z
    simp [actualWickLetterAction432,add_mul]; abel
  map_smul' a x:=by
    ext z
    change actualWickLetterAction432 (Finsupp.linearCombination ℂ u (a • x))
      (Finsupp.linearCombination ℂ d (a • x)) z =
      a • actualWickLetterAction432 (Finsupp.linearCombination ℂ u x)
        (Finsupp.linearCombination ℂ d x) z
    simp [actualWickLetterAction432,smul_mul_assoc,smul_add]

theorem actualWickSideLinearSkew432 (u:σ→V)(d:σ→Module.Dual ℂ V)
    (h:∀ i j,d i (u j)+d j (u i)=0)(x y:σ→₀ℂ):
    Finsupp.linearCombination ℂ d x (Finsupp.linearCombination ℂ u y)+
      Finsupp.linearCombination ℂ d y (Finsupp.linearCombination ℂ u x)=0:=by
  induction x using Finsupp.induction_linear with
  | zero=>simp
  | add x z hx hz=>
    simp only [map_add,LinearMap.add_apply]
    rw [add_add_add_comm,hx,hz,add_zero]
  | single i a=>
    induction y using Finsupp.induction_linear with
    | zero=>simp
    | add y z hy hz=>
      simp only [map_add,LinearMap.add_apply]
      rw [add_add_add_comm,hy,hz,add_zero]
    | single j b=>
      simp only [Finsupp.linearCombination_single,LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul]
      calc
        _=a*b*(d i (u j)+d j (u i)):=by ring
        _=0:=by rw [h,mul_zero]

theorem actualWickSideLinearSquare432 (u:σ→V)(d:σ→Module.Dual ℂ V)
    (h:∀ i j,d i (u j)+d j (u i)=0)(x:σ→₀ℂ):
    actualWickSideLinear432 u d x * actualWickSideLinear432 u d x=0:=by
  ext z
  change actualWickLetterAction432 (Finsupp.linearCombination ℂ u x)
      (Finsupp.linearCombination ℂ d x)
      (actualWickLetterAction432 (Finsupp.linearCombination ℂ u x)
        (Finsupp.linearCombination ℂ d x) z)=0
  have hh:=actualWickLetterActionCAR432
    (Finsupp.linearCombination ℂ u x) (Finsupp.linearCombination ℂ u x)
    (Finsupp.linearCombination ℂ d x) (Finsupp.linearCombination ℂ d x) z
  rw [actualWickSideLinearSkew432 u d h x x,zero_smul] at hh
  have htwo:(2:ℂ) • actualWickLetterAction432 (Finsupp.linearCombination ℂ u x) (Finsupp.linearCombination ℂ d x) (actualWickLetterAction432 (Finsupp.linearCombination ℂ u x) (Finsupp.linearCombination ℂ d x) z) = (0:Ext):=by simpa [two_smul] using hh
  exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)

def actualWickExteriorSideLift432(u:σ→V)(d:σ→Module.Dual ℂ V)
    (h:∀ i j,d i (u j)+d j (u i)=0):
    ExteriorAlgebra ℂ (σ→₀ℂ) →ₐ[ℂ] Module.End ℂ Ext :=
  ExteriorAlgebra.lift ℂ ⟨actualWickSideLinear432 u d,actualWickSideLinearSquare432 u d h⟩

theorem actualWickExteriorSideLiftGenerator432(u:σ→V)(d:σ→Module.Dual ℂ V)
    (h:∀ i j,d i (u j)+d j (u i)=0)(i:σ)(z:Ext):
    actualWickExteriorSideLift432 u d h (ExteriorAlgebra.ι ℂ (signedBasis σ i)) z=
      actualWickLetterAction432 (u i) (d i) z:=by
  unfold actualWickExteriorSideLift432
  rw [ExteriorAlgebra.lift_ι_apply]
  simp [actualWickSideLinear432,actualWickActionLinear432,signedBasis,Finsupp.linearCombination_single]

end XuGap.ActualWickOrderedRecords851
#print axioms XuGap.ActualWickOrderedRecords851.actualWickExteriorSideLift432
#print axioms XuGap.ActualWickOrderedRecords851.actualWickExteriorSideLiftGenerator432
