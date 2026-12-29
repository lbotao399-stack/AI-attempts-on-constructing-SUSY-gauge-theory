import XuGap.ActualStationaryCompleteGraphBudget948
import XuGap.ActualStationaryCompleteFamilyCert948
import XuGap.ActualStationaryInverseRoster948

/-! Actual inverse Taylor packet: same exact Q0 and literal
noncommuting Q0 Z1 Q0, Q0 Z1 Q0 Z1 Q0 − Q0 Z2 Q0. Complete path
radius paid by a fixed 81a reserve, no postulated Q1/Q2 budgets. -/
noncomputable section
namespace XuGap.ActualStationaryCompleteInverseBudget948
open scoped Matrix BigOperators
open XuGap.ActualStationaryGeneratedJetRoster948
open XuGap.ActualStationaryInverseRoster948
open XuGap.ActualStationaryCompleteFamilyBudget948
open XuGap.ActualStationaryCompletePacketBudget948
open XuGap.ActualStationaryCompleteGraphBudget948
open XuGap.ActualStationaryCompleteFamilyCert948
open XuGap.ActualStationaryCompleteRadius948
open XuGap.NativeStationaryInheritanceWeight947
variable {X M:Type} [Fintype X]
variable {d:X→X→ℝ} {ρ:X→M→ℝ} {a:ℝ}

theorem constant_budget (Q:Matrix X X ℂ) (d:X→X→ℝ) (ρ:X→M→ℝ) (a C:ℝ)
    (hrow:∀ x,∑ y,rootedWeight a (d x y)*‖Q x y‖≤C)
    (hcol:∀ y,∑ x,rootedWeight a (d x y)*‖Q x y‖≤C):
    budget (constant (M:=M) Q) d ρ a C := by
  refine ⟨fun x y=>hasSum_fintype _ |>.summable,?_,?_⟩
  · intro x
    simpa [cost,constant,completeRadius,tsum_fintype] using hrow x
  · intro y
    simpa [cost,constant,completeRadius,tsum_fintype] using hcol y

def inverseBudget (Z:Cert d ρ (81*a)) (Q:Matrix X X ℂ) (CQ:ℝ) (hCQ:0≤CQ)
    (hrow:∀ x,∑ y,rootedWeight (81*a) (d x y)*‖Q x y‖≤CQ)
    (hcol:∀ y,∑ x,rootedWeight (81*a) (d x y)*‖Q x y‖≤CQ)
    (hd:∀ x y,0≤d x y) (hρ0:∀ x m,0≤ρ x m)
    (hρ:∀ x y m,ρ x m≤d x y+ρ y m) (ht:∀ x y z,d x z≤d x y+d y z) (ha:0≤a) :
    Cert d ρ a := by
  let q:FC 0 d ρ (81*a):=⟨Unit,constant Q,CQ,hCQ,constant_budget Q d ρ (81*a) CQ hrow hcol⟩
  let z1:FC 1 d ρ (81*a):=⟨Z.p.L1,Z.p.p1,Z.c1,Z.h1,Z.bound.2.1⟩
  let z2:FC 2 d ρ (81*a):=⟨Z.p.L2,Z.p.p2,Z.c2,Z.h2,Z.bound.2.2⟩
  let q81:FC 0 d ρ (3*(3*(3*(3*a)))):=q.weaken hd hρ0 (by linarith)
  let z27:FC 1 d ρ (3*(3*(3*a))):=z1.weaken hd hρ0 (by linarith)
  let q9:FC 0 d ρ (3*(3*a)):=q.weaken hd hρ0 (by linarith)
  let z3:FC 1 d ρ (3*a):=z1.weaken hd hρ0 (by linarith)
  let z23:FC 2 d ρ (3*a):=z2.weaken hd hρ0 (by linarith)
  let q1:FC 0 d ρ a:=q.weaken hd hρ0 (by linarith)
  let f1:FC 1 d ρ a:=
    (((q9.mul z3 hd hρ0 hρ ht (by positivity) (by decide)).mul q1 hd hρ0 hρ ht ha (by decide)).neg)
  let f2a:FC 2 d ρ a :=
    (((q81.mul z27 hd hρ0 hρ ht (by positivity) (by decide)).mul q9 hd hρ0 hρ ht (by positivity) (by decide)).mul z3
      hd hρ0 hρ ht (by positivity) (by decide)).mul q1 hd hρ0 hρ ht ha (by decide)
  let f2b:FC 2 d ρ a :=
    ((q9.mul z23 hd hρ0 hρ ht (by positivity) (by decide)).mul q1 hd hρ0 hρ ht ha (by decide)).neg
  let f2:=f2a.add f2b
  exact ⟨⟨q1.L,f1.L,f2.L,q1.F,f1.F,f2.F⟩,q1.C,f1.C,f2.C,q1.hC,f1.hC,f2.hC,
    q1.bound,f1.bound,f2.bound⟩

theorem inverseBudget_exact (Z:Cert d ρ (81*a)) (Q:Matrix X X ℂ) (CQ:ℝ) (hCQ:0≤CQ)
    (hrow:∀ x,∑ y,rootedWeight (81*a) (d x y)*‖Q x y‖≤CQ)
    (hcol:∀ y,∑ x,rootedWeight (81*a) (d x y)*‖Q x y‖≤CQ)
    (hd:∀ x y,0≤d x y) (hρ0:∀ x m,0≤ρ x m)
    (hρ:∀ x y m,ρ x m≤d x y+ρ y m) (ht:∀ x y z,d x z≤d x y+d y z) (ha:0≤a) :
    (inverseBudget Z Q CQ hCQ hrow hcol hd hρ0 hρ ht ha).p=inverseRoster Z.p Q := by
  rfl

end XuGap.ActualStationaryCompleteInverseBudget948
end

#print axioms XuGap.ActualStationaryCompleteInverseBudget948.constant_budget
#print axioms XuGap.ActualStationaryCompleteInverseBudget948.inverseBudget_exact
