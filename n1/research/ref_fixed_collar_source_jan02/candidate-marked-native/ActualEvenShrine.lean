import YM.CF.Muse.Pure
import YM.CF.Muse.Gates
import ActualSameTagOwnerPrice
import ActualSameTagPhoton

/-! Charge-inclusive physical local flat return. Its old calm
(quarter neutrality) is genuinely false for charged degree two.
Every original locality, exterior support, continuity and gauge
field is retained. Candidate source only. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Oath.SameTag
open Function Filter Metric Finset Fock Pastry Scree Skye Cube Lat
open Hake Haro Urn Matrix SU Prism RG Stilo Lattice
open scoped Topology BigOperators Matrix Matrix.Norms.L2Operator Classical
attribute [local instance] opCStarAlgebra
variable {N P B:Side}
structure EvenShrine (N:Side)(X:Support (More N))(F:Pane N→FC (Dwell N)):Prop where
  warm:LocalOn X F
  tax(U:Pane N):Flour (camp X) (F U)
  glow:Continuous F
  rotor(g:Seat N→SU.E)(U:Pane N):lotY false false (tradew N g) (F U)=F (gauge g U)

namespace EvenShrine
lemma ofNeutral {n:Side}{X:Support (More n)}{F:Pane n→FC (Dwell n)}
    (h:Oath.Shrine n X F):EvenShrine n X F:=⟨h.warm,h.tax,h.glow,h.rotor⟩
lemma emptyT (n:Side)(X:Support (More n)):EvenShrine n X (fun _=>0):=
  ofNeutral (Oath.Shrine.emptyT n X)
lemma yearT {J:Type*}{n:Side}(X:Finset J)(V:Support (More n))(F:J→Pane n→FC (Dwell n))
    (t:∀ i∈X,EvenShrine n V (F i)):EvenShrine n V (fun p=>∑ i∈X,F i p):=
  ⟨fun x y h=>sum_congr rfl (fun i hi=>(t i hi).warm x y h),
    fun x=>Flour.sum X (fun i hi=>(t i hi).tax x),
    continuous_finsetSum _ (fun i hi=>(t i hi).glow),
    fun g x=>(map_sum _ _ _).trans (sum_congr rfl (fun i hi=>(t i hi).rotor g x))⟩
lemma raiseY {n:Side}{X Y:Support (More n)}{F:Pane n→FC (Dwell n)}
    (h:EvenShrine n X F)(hXY:X⊆Y):EvenShrine n Y F:=
  ⟨fun x y k=>h.warm _ _ (fun i v g=>k _ (hXY v) (hXY g)),
    fun i=>(h.tax i).lift (fun j p=>mem_filter.mpr ⟨mem_univ _,hXY (mem_filter.mp p).2⟩),
    h.glow,h.rotor⟩
end EvenShrine

private lemma reorder4 {A B C D X:Type*}[AddCommMonoid X]
    (u:Finset A)(v:Finset B)(a:Finset C)(b:Finset D)(F:A→B→C→D→X):
    (∑ i∈u,∑ j∈v,∑ k∈a,∑ l∈b,F i j k l)=
      ∑ k∈a,∑ l∈b,∑ i∈u,∑ j∈v,F i j k l:=by
  simp_rw [sum_comm (s:=v) (t:=a),sum_comm (s:=v) (t:=b),sum_comm (s:=u) (t:=a),sum_comm (s:=u) (t:=b)]

lemma riteSame (b:Bool)(i j:Rock (mid N B))(g:Seat (mid N B)→SU.E)(Z:Op Slot):
    lotY false false (tradew (mid N B) g) (lineSame b i j Z)=
      lineSame b i j (gemT (g (node i.1)) b*Z*(gemT (g (node j.1)) b)ᵀ) := by
  let U:=gemT (g (node i.1)) b
  let V:=gemT (g (node j.1)) b
  let S:=univ (α:=SU.Slot)
  let X(x y u v:SU.Slot):=((1/2:ℂ)*Z x y) •
    (U u x • put (b,(i,u))*(V v y • put (b,(j,v))))
  unfold lineSame
  simp_rw [map_sum,lonY,map_mul,yu_G,sum_mul,mul_sum,smul_sum]
  change (∑ x∈S,∑ y∈S,∑ i∈S,∑ j∈S,X x y i j)=_
  rw [reorder4]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  simp only [Matrix.mul_apply,sum_mul,Finset.mul_sum,Finset.sum_smul]
  rw [sum_comm]
  apply sum_congr rfl
  intro ia _
  apply sum_congr rfl
  intro ja _
  unfold X
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,smul_smul]
  congr 1
  ring

lemma lineSame_support (b:Bool)(i j:Rock (mid N B))(P:Op Slot)
    (X:Support (Domain N B))(hi:node i.1∈X)(hj:node j.1∈X):
    Flour (camp X) (lineSame b i j P):=
  Flour.sum _ fun p _=>Flour.sum _ fun q _=>
    (Flour.putPut _ (show (b,(i,p))∈camp X from mem_filter.mpr ⟨mem_univ _,hi⟩)
      (show (b,(j,q))∈camp X from mem_filter.mpr ⟨mem_univ _,hj⟩)).smul _

lemma taxiSame_cont (u0:Ket SU.Aux)(hu0:‖u0‖=1)(b:Bool)
    (i j:Rock (mid N B))(K:Op Slot):
    Continuous (fun U:Pane (mid N B)=>taxiSame u0 b U i j K) := by
  unfold taxiSame
  cases b <;>
    simp only [if_true,if_false,turnTrue,turnFalse,unturnTrue,unturnFalse,Haro.taxi] <;>
    fun_prop

lemma flatLineSame (u0:Ket SU.Aux)(hu0:‖u0‖=1)(b:Bool)
    (i j:Rock (mid N B))(K:Op Slot)(X:Support (Domain N B))
    (hi:node i.1∈X)(hj:node j.1∈X)
    (hpath:Haro.reelQ (posG i) (shiftH (posG i) (posG j))⊆X)
    (hcomm:∀ a:SU.E,Commute
      (if b then turnTrue (Jc u0) K else turnFalse (Jc u0) K) (mater a)):
    EvenShrine (mid N B) X (fun U=>lineSame b i j (taxiSame u0 b U i j K)) := by
  refine ⟨?_,fun U=>lineSame_support b i j _ X hi hj,?_,?_⟩
  · intro U V h
    have e:travel U (posG i) (shiftH (posG i) (posG j))=
      travel V (posG i) (shiftH (posG i) (posG j)):=
      travel_local _ _ U V (fun p a b=>h p
        (hpath (List.mem_toFinset.mpr a)) (hpath (List.mem_toFinset.mpr b)))
    unfold taxiSame Haro.taxi
    rw [e]
  · unfold lineSame
    apply continuous_finsetSum
    intro p _
    apply continuous_finsetSum
    intro q _
    exact (continuous_const.mul ((taxiSame_cont u0 hu0 b i j K).matrix_elem p q)).smul continuous_const
  · intro g U
    rw [riteSame]
    cases b
    · simp only [if_false] at hcomm
      rw [taxiSame_false_cov u0 hu0 U i j K hcomm g]
      rfl
    · simp only [if_true] at hcomm
      rw [taxiSame_true_cov u0 U i j K hcomm g]
      rfl

end YM.CF.Oath.SameTag
