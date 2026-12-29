import XuGap.ActualStationaryCompletePacketRate948
import XuGap.ActualStationaryGraphRoster948

/-! Generated H_k source from actual complete primitive packets.
Every actual graph multiplication, inverse-slot occurrence and lower
subtraction keeps literal labels. A fixed reserve 27 a before L
selection suffices for this graph expression. -/
noncomputable section
namespace XuGap.ActualStationaryCompleteGraphBudget948
open XuGap.ActualStationaryGeneratedJetRoster948 XuGap.ActualStationaryGraphRoster948
open XuGap.ActualStationaryCompletePacketBudget948 XuGap.ActualStationaryCompletePacketRate948
variable {X M:Type} [Fintype X]

structure Cert (d:X→X→ℝ) (ρ:X→M→ℝ) (a:ℝ) where
  p : Packet X M
  c0 : ℝ
  c1 : ℝ
  c2 : ℝ
  h0 : 0≤c0
  h1 : 0≤c1
  h2 : 0≤c2
  bound : packetBudget p d ρ a c0 c1 c2

variable {d:X→X→ℝ} {ρ:X→M→ℝ} {a b:ℝ}

def Cert.weaken (A:Cert d ρ b) (hd:∀ x y,0≤d x y) (hρ0:∀ x m,0≤ρ x m)
    (h:a≤b):Cert d ρ a :=
  ⟨A.p,A.c0,A.c1,A.c2,A.h0,A.h1,A.h2,packet_rate A.p d ρ hd hρ0 a b A.c0 A.c1 A.c2 h A.bound⟩

def Cert.add (A B:Cert d ρ a):Cert d ρ a :=
  ⟨packetAdd A.p B.p,A.c0+B.c0,A.c1+B.c1,A.c2+B.c2,
    add_nonneg A.h0 B.h0,add_nonneg A.h1 B.h1,add_nonneg A.h2 B.h2,
    packet_add_budget A.p B.p d ρ a A.c0 A.c1 A.c2 B.c0 B.c1 B.c2 A.bound B.bound⟩

def Cert.neg (A:Cert d ρ a):Cert d ρ a :=
  ⟨packetNeg A.p,A.c0,A.c1,A.c2,A.h0,A.h1,A.h2,
    packet_neg_budget A.p d ρ a A.c0 A.c1 A.c2 A.bound⟩

def Cert.sub (A B:Cert d ρ a):Cert d ρ a:=A.add B.neg

def Cert.mul (A:Cert d ρ (3*a)) (B:Cert d ρ a)
    (hd:∀ x y,0≤d x y) (hρ0:∀ x m,0≤ρ x m)
    (hρ:∀ x y m,ρ x m≤d x y+ρ y m) (ht:∀ x y z,d x z≤d x y+d y z)
    (ha:0≤a):Cert d ρ a :=
  ⟨packetMul A.p B.p,3*A.c0*B.c0,3*A.c0*B.c1+3*A.c1*B.c0,
    (3*A.c0*B.c2+3*A.c1*B.c1)+3*A.c2*B.c0,
    mul_nonneg (mul_nonneg (by norm_num) A.h0) B.h0,
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) A.h0) B.h1) (mul_nonneg (mul_nonneg (by norm_num) A.h1) B.h0),
    add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) A.h0) B.h2) (mul_nonneg (mul_nonneg (by norm_num) A.h1) B.h1)) (mul_nonneg (mul_nonneg (by norm_num) A.h2) B.h0),
    packet_mul_budget A.p B.p d ρ hd hρ0 hρ ht a A.c0 A.c1 A.c2 B.c0 B.c1 B.c2 ha
      A.h0 A.h1 A.h2 B.h0 B.h1 B.h2 A.bound B.bound⟩

def graphBudget (U H Dd Q D G:Cert d ρ (27*a))
    (hd:∀ x y,0≤d x y) (hρ0:∀ x m,0≤ρ x m)
    (hρ:∀ x y m,ρ x m≤d x y+ρ y m) (ht:∀ x y z,d x z≤d x y+d y z)
    (ha:0≤a):Cert d ρ a := by
  let U9:Cert d ρ (3*(3*a)):=U.weaken hd hρ0 (by linarith)
  let H9:Cert d ρ (3*(3*a)):=H.weaken hd hρ0 (by linarith)
  let H1:Cert d ρ a:=H.weaken hd hρ0 (by linarith)
  let Dd27:Cert d ρ (3*(3*(3*a))):=Dd.weaken hd hρ0 (by ring_nf; rfl)
  let Q9:Cert d ρ (3*(3*a)):=Q.weaken hd hρ0 (by linarith)
  let D3:Cert d ρ (3*a):=D.weaken hd hρ0 (by linarith)
  let G3:Cert d ρ (3*a):=G.weaken hd hρ0 (by linarith)
  let E:=U9.sub H9
  let P:=((Dd27.mul Q9 hd hρ0 hρ ht (by positivity)).mul D3 hd hρ0 hρ ht (by positivity)).neg
  let M:=P.sub G3
  exact (E.mul M hd hρ0 hρ ht (by positivity)).mul H1 hd hρ0 hρ ht ha

theorem graphBudget_exact (U H Dd Q D G:Cert d ρ (27*a))
    (hd:∀ x y,0≤d x y) (hρ0:∀ x m,0≤ρ x m)
    (hρ:∀ x y m,ρ x m≤d x y+ρ y m) (ht:∀ x y z,d x z≤d x y+d y z)
    (ha:0≤a):
    (graphBudget U H Dd Q D G hd hρ0 hρ ht ha).p=graphRoster U.p H.p Dd.p Q.p D.p G.p := by
  rfl

end XuGap.ActualStationaryCompleteGraphBudget948
end

#print axioms XuGap.ActualStationaryCompleteGraphBudget948.graphBudget
#print axioms XuGap.ActualStationaryCompleteGraphBudget948.graphBudget_exact
