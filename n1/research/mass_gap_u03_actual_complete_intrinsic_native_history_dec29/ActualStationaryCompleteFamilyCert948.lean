import XuGap.ActualStationaryCompleteFamilyAdd948
import XuGap.ActualStationaryCompletePacketRate948

/-! Degree-specific complete-path certificates with literal
variable label type. Products carry the exact (site,left,right)
roster and distinct ordered source slots. -/
noncomputable section
namespace XuGap.ActualStationaryCompleteFamilyCert948
open XuGap.ActualStationaryGeneratedRoster948 XuGap.ActualStationaryGeneratedRosterAdd948
open XuGap.ActualStationaryCompleteFamilyBudget948 XuGap.ActualStationaryCompleteFamilyAdd948
open XuGap.ActualStationaryCompletePacketRate948
variable {X M:Type} [Fintype X]

structure FC (k:ℕ) (d:X→X→ℝ) (ρ:X→M→ℝ) (a:ℝ) where
  L : Type
  F : Family X M L k
  C : ℝ
  hC : 0≤C
  bound : budget F d ρ a C

variable {d:X→X→ℝ} {ρ:X→M→ℝ} {a b:ℝ} {k l:ℕ}

def FC.weaken (A:FC k d ρ b) (hd:∀ x y,0≤d x y) (hρ0:∀ x m,0≤ρ x m)
    (h:a≤b):FC k d ρ a :=
  ⟨A.L,A.F,A.C,A.hC,budget_rate A.F d ρ hd hρ0 a b A.C h A.bound⟩

def FC.add (A B:FC k d ρ a):FC k d ρ a :=
  ⟨A.L⊕B.L,addFamily A.F B.F,A.C+B.C,add_nonneg A.hC B.hC,
    add_budget A.F B.F d ρ a A.C B.C A.bound B.bound⟩

def FC.neg (A:FC k d ρ a):FC k d ρ a :=
  ⟨A.L,negFamily A.F,A.C,A.hC,
    XuGap.ActualStationaryCompletePacketBudget948.neg_budget A.F d ρ a A.C A.bound⟩

def FC.mul (A:FC k d ρ (3*a)) (B:FC l d ρ a)
    (hd:∀ x y,0≤d x y) (hρ0:∀ x m,0≤ρ x m)
    (hρ:∀ x y m,ρ x m≤d x y+ρ y m) (ht:∀ x y z,d x z≤d x y+d y z)
    (ha:0≤a) (hl:l≤2):FC (k+l) d ρ a :=
  ⟨X×(A.L×B.L),product A.F B.F,3*A.C*B.C,
    mul_nonneg (mul_nonneg (by norm_num) A.hC) B.hC,
    product_budget A.F B.F d ρ hd hρ0 hρ ht a A.C B.C ha A.hC B.hC hl A.bound B.bound⟩

end XuGap.ActualStationaryCompleteFamilyCert948
end

#print axioms XuGap.ActualStationaryCompleteFamilyCert948.FC.mul
