import ActualPortFockSubsetGrade432
/-! Exact light rebind of native YM.CF.Sedge.Flake hoist construction.
This uses identical ordered occupation basis, literal put/take CAR and
spectator disjointness; no changed signs or fitted map. All names are
fresh to permit later original-name coimport. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Fock
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace BigOperators Topology
open Finset NormedSpace Filter Function
attribute [local instance] opCStarAlgebra
variable {n m: Type*} [LinearOrder n][LinearOrder m][Fintype n][Fintype m]
set_option maxHeartbeats 1200000
structure actualPortLightDeck432 (f:m↪n)(s:Finset n):Prop where
  splitL:Disjoint ((univ:Finset m).map f) s
lemma actualPortLightCoil_hit432(f:m↪n)(i:m):f i∈(univ:Finset m).map f:=mem_map.mpr ⟨i,mem_univ _,rfl⟩
variable (f:m↪n)(s:Finset n)(h:actualPortLightDeck432 f s)
def actualPortLightKnot432 (t:Finset m): Wave n:= acts (((t.sort (·≤·)).map (fun i=> put (f i))).prod) (basisKet s)
def actualPortLightFog432 (t:Finset m):=s∪ t.map f
lemma actualPortLightKnot_empty432:actualPortLightKnot432 f s ∅=basisKet s:=by simp [actualPortLightKnot432]
lemma actualPortLightKnots432 (t:Finset m) (i:m) (h:∀ j∈t,i<j): actualPortLightKnot432 f s (insert i t)=acts (put (f i)) (actualPortLightKnot432 f s t):= by
  unfold actualPortLightKnot432; rw [sort_insert _ (fun j g=> (h j g).le) (fun g=>lt_irrefl _ (h _ g)),List.map_cons,List.prod_cons,act_mul]
lemma actualPortLightKinds432 (t:Finset m) (i:m)(h:i∉t): actualPortLightKnot432 f s (insert i t)=parity i t • acts (put (f i)) (actualPortLightKnot432 f s t):=by
  induction t using induction_on_min with
  | empty=> rw [actualPortLightKnots432 _ _ _ _ (by simp)]; simp [parity]
  | insert j t e ih=>
    have he : j∉t:=fun g=>lt_irrefl _ (e _ g)
    simp only [mem_insert,not_or] at h
    rcases lt_or_gt_of_ne h.1 with ht|ht
    · have hx:∀ k∈insert j t,i<k:=fun k hk=>(mem_insert.mp hk).elim (fun l=>l.symm ▸ ht) (fun p=>ht.trans (e k p))
      rw [actualPortLightKnots432 _ _ _ _ hx]; unfold parity; rw [Finset.filter_eq_empty_iff.mpr (fun _ l=>not_lt.mpr (hx _ l).le)]; simp
    have hx:∀ k∈insert i t,j<k:=fun k hk=>(mem_insert.mp hk).elim (fun l=>l.symm ▸ ht) (fun p=>e k p)
    rw [insert_comm i,actualPortLightKnots432 _ _ _ _ hx,ih h.2, actualPortLightKnots432 _ _ _ _ e,map_smul, parity_lo t i j ht he,←act_mul,←act_mul]
    nth_rw 1 [show put (f j)*put (f i)=_ from eq_neg_of_add_eq_zero_left (put_put ..)]
    simp [act_neg]
def actualPortLightGritL432: Wave m →ₗ[ℂ] Wave n where
  toFun x:= ∑ i,x.ofLp i • actualPortLightKnot432 f s i
  map_add' := fun x y=>by simp [add_smul,sum_add_distrib]
  map_smul' := fun c x=>by simp [smul_sum,mul_smul]
def actualPortLightHoist432 :Wave m→L[ℂ] Wave n:=(actualPortLightGritL432 f s).toContinuousLinearMap
lemma actualPortLightHoops432 (t:Finset m):actualPortLightHoist432 f s (basisKet t)=actualPortLightKnot432 f s t:=by change ∑ i,_=_; simp [ite_smul]
lemma actualPortLightHoist_put432 (i:m)(x:Wave m): actualPortLightHoist432 f s (acts (put i) x)=acts (put (f i)) (actualPortLightHoist432 f s x):=by
  nth_rw 1 2 [←basis_expand x]; rw [map_sum,map_sum,map_sum,map_sum]; apply sum_congr rfl; intro j _
  rw [map_smul,map_smul,map_smul,map_smul]; congr 1; rw [put_act, actualPortLightHoops432]; by_cases g:i∈j
  · rw [if_pos g,map_zero]; nth_rw 1 [←insert_erase g]; rw [actualPortLightKinds432 _ _ _ _ (by simp),map_smul,←act_mul,show put (f i)*_=0 by nth_rw 1 2 [←create_put]; rw [create_sq],act_zero,smul_zero] -- tune
  rw [if_neg g,map_smul, actualPortLightHoops432,actualPortLightKinds432 _ _ j i g, smul_smul,parity_sq,one_smul]
include h
lemma actualPortLightResidueD432(i:m):f i∉s:= Finset.disjoint_left.mp h.splitL (actualPortLightCoil_hit432 f i)
lemma actualPortLightShade432(t:Finset m)(i:m): f i∈actualPortLightFog432 f s t↔ i∈t:=by simp [actualPortLightFog432,actualPortLightResidueD432 _ _ h]
lemma actualPortLightHoist_t432 (i:m)(x:Wave m):actualPortLightHoist432 f s (acts (takeF i) x)=acts (takeF (f i)) (actualPortLightHoist432 f s x):=by
  have hx (t:Finset m):actualPortLightHoist432 f s (acts (takeF i) (basisKet t))=acts (takeF (f i)) (actualPortLightHoist432 f s (basisKet t)):=by
    induction t using Finset.induction_on with
    | empty=> rw [actualPortLightHoops432,take_act, actualPortLightKnot_empty432]; rw [take_act,if_neg (actualPortLightResidueD432 _ _ h _)]; simp
    | @insert j t g ih=>
      rw [create_basis_is j t g,map_smul,map_smul,map_smul, map_smul,actualPortLightHoist_put432,←act_mul,←act_mul (takeF (f i))]
      rw [show takeF i*put j= _ from eq_sub_of_add_eq (mixed i j),show takeF (f i)*put (f j)=_ from eq_sub_of_add_eq (mixed ..),act_sub,act_sub,map_sub,act_mul,actualPortLightHoist_put432,ih,act_mul]; by_cases v:i=j<;> simp [v]
  nth_rw 1 2 [←basis_expand x]; simp_rw [map_sum,map_smul,hx]

lemma actualPortLightKnotW432 (t:Finset m): ∃ c:ℂ, star c*c=1 ∧ actualPortLightKnot432 f s t=c • basisKet (actualPortLightFog432 f s t):=by
  induction t using Finset.induction_on with
  | empty=> exact ⟨1,by simp,by simp [actualPortLightKnot_empty432,actualPortLightFog432]⟩
  | @insert i t e ih=>
    obtain ⟨c,hc,hx⟩:=ih; refine ⟨parity i t*c*parity (f i) (actualPortLightFog432 f s t),?_,?_⟩
    · let a:=parity i t; let b:=parity (f i) (actualPortLightFog432 f s t)
      have hy (i) (t:Finset m):star (parity i t)=parity i t:=by simp [parity]
      change star (a*c*b)*(a*c*b)=1; rw [star_mul,star_mul, hy,show star b=b by unfold b parity; simp]
      calc b*(_*a)*(a*c*b)=(star c*c)*(a*a)*(b*b):=by ac_rfl
           _ = _:=by rw [hc,parity_sq,parity_sq]; simp
    rw [actualPortLightKinds432 _ _ _ _ e,hx,map_smul,put_act, if_neg ((actualPortLightShade432 _ _ h _ _).not.mpr e),smul_smul,smul_smul, show insert (f i) (actualPortLightFog432 f s t)=actualPortLightFog432 f s (insert i t) from ?_]
    ext; simp [actualPortLightFog432,or_left_comm]

end YM.CF.Fock
#print axioms YM.CF.Fock.actualPortLightHoops432
#print axioms YM.CF.Fock.actualPortLightHoist_put432
#print axioms YM.CF.Fock.actualPortLightHoist_t432
#print axioms YM.CF.Fock.actualPortLightKnotW432
