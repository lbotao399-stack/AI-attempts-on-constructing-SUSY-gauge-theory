import XuGap.ActualU2SinglePairWick
import XuGap.ActualU2CenteredWickInverse
namespace XuGap.ActualU2FinitePairWick
noncomputable section
open scoped BigOperators
open CliffordAlgebra ActualU2SinglePairWick ActualU2PairParticleHole ActualU2FieldExteriorRepresentation ActualU2CenteredWickInverse
variable {V:Type*} [AddCommGroup V] [Module ℂ V]
local notation "E" => ExteriorAlgebra ℂ V
abbrev PairContraction (V:Type*) [AddCommGroup V] [Module ℂ V] := ℂ×Module.Dual ℂ V×Module.Dual ℂ V
def sumB (L:List (PairContraction V)):LinearMap.BilinForm ℂ V :=
  (L.map fun p=>wedgeB p.1 p.2.1 p.2.2).sum
theorem sumB_zero (L:List (PairContraction V)):
    (sumB L).toQuadraticMap=(0:QuadraticForm ℂ V)-0 := by
  induction L with
  | nil => simp [sumB]
  | cons p L ih =>
    change (wedgeB p.1 p.2.1 p.2.2+sumB L).toQuadraticMap=_
    rw [LinearMap.BilinMap.toQuadraticMap_add,wedgeB_zero,ih]
    simp
def applyPair (p:PairContraction V) (x:E):E :=
  x-p.1 • contractLeft p.2.2 (contractLeft p.2.1 x)
def finitePairWick (L:List (PairContraction V)) (x:E):E :=
  L.foldr applyPair x
theorem finite_pair_wick_changeForm (L:List (PairContraction V)) (x:E):
    changeForm (sumB_zero L) x=finitePairWick L x := by
  induction L generalizing x with
  | nil =>
    change changeForm changeForm.zero_proof x=x
    exact changeForm_self_apply x
  | cons p L ih =>
    have hs:sumB (p::L)=sumB L+wedgeB p.1 p.2.1 p.2.2 := by
      change wedgeB p.1 p.2.1 p.2.2+sumB L=_
      exact add_comm _ _
    have hh:=changeForm_changeForm (sumB_zero L) (wedgeB_zero p.1 p.2.1 p.2.2) x
    have hc : ∀ (B C:LinearMap.BilinForm ℂ V) (h:B=C)
        (hb:B.toQuadraticMap=(0:QuadraticForm ℂ V)-0)
        (hc:C.toQuadraticMap=(0:QuadraticForm ℂ V)-0),changeForm hb x=changeForm hc x := by
      intro B C h hb hc; subst C; rfl
    rw [hc _ _ hs _ (changeForm.add_proof (sumB_zero L) (wedgeB_zero p.1 p.2.1 p.2.2)),←hh,ih,single_pair_changeForm]
    rfl

def nativeContactPairs {p:ℕ} (plus:Fin p→Bool):List (PairContraction (PVec p)) :=
  List.ofFn fun a:Fin p=>(chirSign (plus a),LinearMap.proj (a,0),LinearMap.proj (a,1))
theorem actual_contact_sumB {p:ℕ} (plus:Fin p→Bool):sumB (nativeContactPairs plus)=contactB plus := by
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  rw [contactB_apply,Fintype.sum_prod_type]
  unfold sumB nativeContactPairs
  rw [List.map_ofFn,List.sum_ofFn]
  simp only [Function.comp_apply,LinearMap.sum_apply,Fin.sum_univ_two]
  apply Finset.sum_congr rfl
  intro a _
  change chirSign (plus a)*(u (a,0)*v (a,1)-u (a,1)*v (a,0))=_
  simp [pairSign,partner]
  ring
theorem actual_contact_wick_pair_product {p:ℕ} (plus:Fin p→Bool) (x:PFock p):
    changeForm (contactB_zeroQuadratic plus) x=finitePairWick (nativeContactPairs plus) x := by
  rw [←finite_pair_wick_changeForm]
  have hc : ∀ (B C:LinearMap.BilinForm ℂ (PVec p)) (h:B=C)
      (hb:B.toQuadraticMap=(0:QuadraticForm ℂ (PVec p))-0)
      (hc:C.toQuadraticMap=(0:QuadraticForm ℂ (PVec p))-0),changeForm hb x=changeForm hc x := by
    intro B C h hb hc; subst C; rfl
  exact hc _ _ (actual_contact_sumB plus).symm _ _
#print axioms sumB_zero
#print axioms finite_pair_wick_changeForm
#print axioms actual_contact_sumB
#print axioms actual_contact_wick_pair_product
end
end XuGap.ActualU2FinitePairWick
