import OriginalActualNativeSignedRootedPredictor851
import Mathlib.Tactic

/-! Every actual signed path is charged occurrence by occurrence:
positive read at its current site, negative read at the stored
predecessor. Translation preserves injection of the starting sites,
so summing one occurrence costs at most one full fine-link energy. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 150000
variable {n:ℕ}[NeZero n] {Y:Type}[Fintype Y]

theorem rawTopNativeSignedStepEnergy432(v:Link n→ℝ)(f:Y→Site n)(hf:Function.Injective f)(t:Step):
    ∑y:Y,(stepVal v (f y) t)^2≤∑e:Link n,(v e)^2:=by
  classical
  cases t with
  | inl j=>
    let g:=fun y:Y=>(f y,j)
    have hg:Function.Injective g:=fun a b h=>hf (congrArg Prod.fst h)
    change (∑y:Y,(v (g y))^2)≤_
    rw [←Finset.sum_image (f:=fun e:Link n=>(v e)^2) (s:=Finset.univ) hg.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>sq_nonneg _)
  | inr j=>
    let g:=fun y:Y=>(retreat (f y) j,j)
    have hg:Function.Injective g:=by
      intro a b h
      apply hf
      have hh:=congrArg (fun u:Link n=>advance u.1 j) h
      simpa [g,advance_retreat] using hh
    simp only [stepVal,neg_sq]
    change (∑y:Y,(v (g y))^2)≤_
    rw [←Finset.sum_image (f:=fun e:Link n=>(v e)^2) (s:=Finset.univ) hg.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>sq_nonneg _)

theorem rawTopNativeSignedStepInjective432(f:Y→Site n)(hf:Function.Injective f)(t:Step):
    Function.Injective (fun y=>stepEnd (f y) t):=by
  intro a b h
  apply hf
  cases t with
  | inl j=>simpa [stepEnd,retreat_advance] using congrArg (fun x=>retreat x j) h
  | inr j=>simpa [stepEnd,advance_retreat] using congrArg (fun x=>advance x j) h

theorem rawTopNativeSignedPathEnergyGeneric432(v:Link n→ℝ)(f:Y→Site n)(hf:Function.Injective f)(p:List Step):
    ∑y:Y,(sumSigned v (f y) p)^2≤(p.length:ℝ)^2*∑e:Link n,(v e)^2:=by
  classical
  induction p generalizing f with
  | nil=>simp [sumSigned]
  | cons t p ih=>
    cases p with
    | nil=>
      simpa [sumSigned] using rawTopNativeSignedStepEnergy432 v f hf t
    | cons u p=>
      let r:ℝ:=(List.cons u p).length
      let E:=∑e:Link n,(v e)^2
      let a:=fun y:Y=>stepVal v (f y) t
      let b:=fun y:Y=>sumSigned v (stepEnd (f y) t) (u::p)
      have hr:0<r:=by unfold r; exact_mod_cast Nat.succ_pos p.length
      have hA:∑y:Y,(a y)^2≤E:=rawTopNativeSignedStepEnergy432 v f hf t
      have hB:∑y:Y,(b y)^2≤r^2*E:=ih (fun y=>stepEnd (f y) t) (rawTopNativeSignedStepInjective432 f hf t)
      have hc(y:Y):(a y+b y)^2≤(r+1)*((a y)^2+(b y)^2/r):=by
        apply le_of_mul_le_mul_right _ hr
        have heq : ((r+1)*((a y)^2+(b y)^2/r))*r=(r+1)*(r*(a y)^2+(b y)^2):=by
          field_simp [hr.ne']
          <;> ring
        rw [heq]
        nlinarith [sq_nonneg (r*a y-b y)]
      change ∑y:Y,(a y+b y)^2≤(↑(List.length (t::u::p)):ℝ)^2*E
      calc
        _≤∑y:Y,(r+1)*((a y)^2+(b y)^2/r):=Finset.sum_le_sum (fun y _=>hc y)
        _=(r+1)*((∑y:Y,(a y)^2)+(∑y:Y,(b y)^2)/r):=by
          rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_div]
        _≤(r+1)*(E+r^2*E/r):=mul_le_mul_of_nonneg_left
          (add_le_add hA (div_le_div_of_nonneg_right hB hr.le)) (by positivity)
        _=_:=by
          have hr':(↑(List.length (t::u::p)):ℝ)=r+1:=by unfold r;simp
          rw [hr']
          field_simp [hr.ne']
          <;> ring
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeSignedPathEnergyGeneric432
