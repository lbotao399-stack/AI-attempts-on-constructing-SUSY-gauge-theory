import ChargeLimit.WordOperators
import ChargeLimit.OperatorBarrel

/-! The maps on translation invariants, in operator norm, depend
continuously on each Schwartz letter. No quantitative bound on the
dependence of the row constants on test functions is assumed. -/
noncomputable section
open Paper Filter
open scoped Topology InnerProductSpace
namespace ChargeLimit.Vacua
open Physical Ordered GNS
variable {T : QuantumTheory} {W : SectorBase T}

lemma reverse_append (T : QuantumTheory) (a b : Word) :
    reverseProduct T (a ++ b) = reverseProduct T b * reverseProduct T a := by
  induction a with
  | nil => simp [reverseProduct]
  | cons e a ih =>
    rcases e with ⟨l,f⟩
    simp [reverseProduct,ih,mul_assoc]

lemma reverse_slot (W : SectorBase T) (a b : Word) (l : Paper.Field) (p : T.domain) :
    Continuous fun f => (reverseProduct T (a ++ (l,f)::b) p:T.H) := by
  let V := kinBase W
  let u := reverseProduct T a p
  have hc (j : Paper.Field) :
      Continuous fun f => (reverseProduct T b (T.field j f u):T.H) := by
    let L := (reverseProduct T b).comp (insertion V [] j u)
    have hw (x : T.domain) : Continuous fun f => ⟪x,L f⟫_ℂ := by
      have he (f : Test) : ⟪x,L f⟫_ℂ = ⟪(product T b x:T.H),(T.field j f u:T.H)⟫_ℂ :=
        ((product_adj V b).symm x _).symm
      simp_rw [he]
      exact W.tempered _ _ _
    exact continuous_subtype_val.comp (strong_test L hw)
  simp only [reverse_append,reverseProduct,Module.End.mul_apply,dagger,LinearMap.sum_apply,
    LinearMap.smul_apply,map_sum,map_smul,Submodule.coe_sum,Submodule.coe_smul]
  exact continuous_finsetSum _ fun j _ => ((hc j).comp continuous_mirror).const_smul _

namespace Family
variable (F : Family W)

def inserted (a b : Word) (l : Paper.Field) : Test →ₗ[ℂ] (Fixed W →L[ℂ] T.H) where
  toFun f := F.apply (a ++ (l,f)::b)
  map_add' f g := by simpa using F.slot a b l f g 1
  map_smul' z f := by
    have he : F.apply (a ++ (l,(0:Test))::b) = 0 := by
      have hh := F.slot a b l 0 0 1
      simpa using hh
    simpa [he] using F.slot a b l f 0 z

theorem continuous_apply (a b : Word) (l : Paper.Field) :
    Continuous fun f => F.apply (a ++ (l,f)::b) := by
  apply op_continuous W (F.inserted a b l)
  intro x p
  change Continuous fun f => ⟪F.apply (a ++ (l,f)::b) x,(p:T.H)⟫_ℂ
  simp_rw [F.image _ x p]
  exact continuous_const.inner (reverse_slot W a b l p)

theorem continuous_matrix (a b : Word) (l : Paper.Field) :
    Continuous fun f => F.matrix (a ++ (l,f)::b) :=
  continuous_const.clm_comp (F.continuous_apply a b l)

end Family
end ChargeLimit.Vacua
