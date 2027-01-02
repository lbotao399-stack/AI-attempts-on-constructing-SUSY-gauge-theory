import YM.CF.Sedge.Fleet
set_option autoImplicit false
noncomputable section
namespace YM.CF.Fock
open Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators
variable {n m:Type*} [Fintype n] [LinearOrder n] [Fintype m] [LinearOrder m]
variable (f:m↪n) (s s':Finset n) (h:Deck f s) (h':Deck f s')

/-- Move a genuinely discarded letter across the actual ordered
retained creation list. Every anticommutation is explicit. -/
lemma discarded_commute (L:FC n) (l:List m)
    (hL:∀ i, L*put (f i)= -(put (f i)*L)) :
    L*(l.map (fun i=>put (f i))).prod =
      (-1:ℂ)^l.length • ((l.map (fun i=>put (f i))).prod*L) := by
  induction l with
  | nil=>simp
  | cons i l ih=>
    simp only [List.map_cons,List.prod_cons,List.length_cons,pow_succ]
    rw [←mul_assoc,hL,neg_mul,mul_assoc,ih,Algebra.mul_smul_comm,←mul_assoc]
    rw [show (-1:ℂ)^l.length * -1 = -((-1:ℂ)^l.length) by ring,neg_smul]

/-- The retained Fock parity, including arbitrary embedding order,
arises from the exact hoist definition, not an unsigned partial trace. -/
lemma discarded_hoist_basis (L:FC n) (c:ℂ)
    (hL:∀ i,L*put (f i)= -(put (f i)*L))
    (hs:acts L (basisKet s)=c • basisKet s') (t:Finset m) :
    acts L (hoist f s (basisKet t)) =
      ((-1:ℂ)^t.card*c) • hoist f s' (basisKet t) := by
  rw [hoops,hoops,knot,knot,←act_mul,discarded_commute f L _ hL]
  rw [act_smul,act_mul,hs,map_smul,smul_smul]
  simp

/-- Entrywise all-state adjoint version. This is the exact frozen
mask channel, before deciding any source-specific irrelevance. -/
lemma discarded_pail_entry (L:FC n) (c:ℂ)
    (hL:∀ i,star L*put (f i)= -(put (f i)*star L))
    (hs:acts (star L) (basisKet s)=c • basisKet s') (t:Finset m) (x:Wave n) :
    (pailL f s (acts L x)).ofLp t =
      star ((-1:ℂ)^t.card*c) * (pailL f s' x).ofLp t := by
  rw [←basis_inner,pails _ _ h,←act_inner,discarded_hoist_basis f s s' _ _ hL hs]
  rw [inner_smul_left,pails _ _ h',basis_inner]

end YM.CF.Fock
