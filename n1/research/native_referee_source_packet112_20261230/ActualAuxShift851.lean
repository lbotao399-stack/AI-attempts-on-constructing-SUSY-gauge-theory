import Paper.Step24

set_option maxRecDepth 2048
noncomputable section
open Matrix Complex
open scoped BigOperators

namespace Paper.ActualAuxShift851
variable {N:ℕ+}

theorem localDerivFar {x y:Paper.Lattice N}(hne:x≠y)(s:Fin 4)(a:Fin 3)(l:Paper.Field)
    (U:GaugeField (N*2)) :
    Paper.deriv (x,s,a) (Paper.latticeField y U l)=0:=by
  have g : ∀ s' a', Paper.deriv (x,s,a) (Paper.gluino (y,s',a') : Paper.Grassmann N)=0 := fun s' a' => by
    have h := Paper.deriv_gen (x,s,a) (y,s',a') (1 : Paper.Grassmann N)
    rw [one_mul,Paper.deriv_one,zero_mul,sub_zero,if_neg (fun q=>hne (congrArg Prod.fst q))] at h
    exact h
  have gg : ∀ s' a' s'' a'', Paper.deriv (x,s,a) (Paper.gluino (y,s',a')*Paper.gluino (y,s'',a'') : Paper.Grassmann N)=0 :=
    fun s' a' s'' a''=>by rw [Paper.deriv_mul,g,g,mul_zero,zero_mul,add_zero]
  cases l with
  | bilinear u =>
    simp only [Paper.latticeField,map_sub,map_nsmul,Paper.deriv_one,sub_zero,map_sum,map_smul,gg,smul_zero,Finset.sum_const_zero]
  | strength ρ σ α =>
    simp only [Paper.latticeField,map_sum,map_smul,g,smul_zero,Finset.sum_const_zero]

def renormField (Z:Matrix Paper.Field Paper.Field ℂ) (y:Paper.Lattice N) (l:Paper.Field)
    (U:GaugeField (N*2)):Paper.Grassmann N :=
  ∑ m, Z l m • Paper.latticeField y U m

def word (Z:Matrix Paper.Field Paper.Field ℂ)(l:List (Paper.Lattice N×Paper.Field))
    (U:GaugeField (N*2)):Paper.Grassmann N :=
  (l.map fun p=>renormField Z p.1 p.2 U).prod

theorem wordDerivFar (Z:Matrix Paper.Field Paper.Field ℂ)(l:List (Paper.Lattice N×Paper.Field))
    (x:Paper.Lattice N)(s:Fin 4)(a:Fin 3)(U:GaugeField (N*2))
    (h:∀p∈l,p.1≠x):Paper.deriv (x,s,a) (word Z l U)=0:=by
  induction l with
  | nil=>simp [word,Paper.deriv_one]
  | cons p l ih=>
    have hd:Paper.deriv (x,s,a) (renormField Z p.1 p.2 U)=0:=by
      unfold renormField
      simp only [map_sum,map_smul]
      apply Finset.sum_eq_zero
      intro m _
      rw [localDerivFar (Ne.symm (h p (by simp))),smul_zero]
    have ht:=ih (fun q hq=>h q (by simp [hq]))
    have hz := Paper.deriv_mul (x,s,a) (renormField Z p.1 p.2 U) (word Z l U)
    rw [hd,ht,mul_zero,zero_mul,add_zero] at hz
    simpa only [word,List.map_cons,List.prod_cons] using hz

theorem auxiliaryShiftSeparated (cut:Paper.Lattice N)(w:Paper.Weight N)
    (Z:Matrix Paper.Field Paper.Field ℂ)(l:List (Paper.Lattice N×Paper.Field))
    (x:Paper.Lattice N)(s:Fin 4)(a:Fin 3)(c:GaugeField (N*2)→ℂ)
    (U:GaugeField (N*2))(h:∀p∈l,p.1≠x):
    Paper.integrand cut w (fun V=>word Z l V*(c V • Paper.slopeForm (Paper.pairForm cut V) (x,s,a))) U=0:=by
  have hh:=Paper.gluino_identity cut w (O:=word Z l) (x,s,a) c U
  unfold Paper.integrand at hh ⊢
  change _ * Paper.berezinOn (Paper.gaussianOn (Paper.pairForm cut U)*(c U • Paper.deriv (x,s,a) (word Z l U)+word Z l U*(c U • Paper.slopeForm (Paper.pairForm cut U) (x,s,a))))=0 at hh
  rw [wordDerivFar Z l x s a U h,smul_zero,zero_add] at hh
  exact hh

#print axioms localDerivFar
#print axioms wordDerivFar
#print axioms auxiliaryShiftSeparated
end Paper.ActualAuxShift851
