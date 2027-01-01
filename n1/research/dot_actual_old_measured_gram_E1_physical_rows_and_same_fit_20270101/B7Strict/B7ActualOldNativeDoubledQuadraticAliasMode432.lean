import B7ActualOldNativeDoubledNodeAP432
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! Exact geometric Fourier character of the physical retained odd-node two-hop
tangent. No interacting or nonlinear effective law is asserted. -/
noncomputable section
namespace B7ActualDoubledQuadratic
open B7ActualOldNativeDoubledNode
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators
variable {n:ℕ} [NeZero n] [n.AtLeastTwo]

def char {m:ℕ} (u:Fin 4→ℂ) (z:Site m) : ℂ :=
  u 0 ^ z.1.val * u 1 ^ z.2.1.val * u 2 ^ z.2.2.1.val * u 3 ^ z.2.2.2.val

def originPhase (u:Fin 4→ℂ) : ℂ := u 0 * u 1 * u 2 * u 3
def sqPhase (u:Fin 4→ℂ) : Fin 4→ℂ := fun a=>u a^2

theorem char_odd (u:Fin 4→ℂ) (x:Site n) :
    char u (siteNode x)=originPhase u * char (sqPhase u) x := by
  rcases x with ⟨x0,x1,x2,x3⟩
  simp only [char,siteNode,oddNode,originPhase,sqPhase,pow_add,pow_one,pow_mul]
  ring

theorem pow_fin_next {m:ℕ} [NeZero m] [m.AtLeastTwo] (u:ℂ) (hu:u^m=1) (z:Fin m) :
    u^(z+1).val = u^z.val*u := by
  have hm : 2≤m:=Nat.AtLeastTwo.prop
  have hz:=z.isLt
  simp only [Fin.val_add,Fin.val_one']
  rw [Nat.mod_eq_of_lt (by omega : 1<m)]
  by_cases ht:z.val+1=m
  · rw [ht,Nat.mod_self,pow_zero,←pow_succ,ht,hu]
  · rw [Nat.mod_eq_of_lt (by omega : z.val+1<m),pow_succ]

theorem char_advance (u:Fin 4→ℂ) (hu:∀ a,u a^(2*n)=1) (z:Site (2*n)) (a:Fin 4) :
    char u (advance z a)=char u z*u a := by
  letI : (2*n).AtLeastTwo := ⟨by have hn:2≤n:=Nat.AtLeastTwo.prop; omega⟩
  rcases z with ⟨z0,z1,z2,z3⟩
  fin_cases a <;> simp [char,advance,pow_fin_next _ (hu _) ] <;> ring

def twoHopTangent (A:Link (2*n)→ℂ) (e:Link n) : ℂ :=
  A (siteNode e.1,e.2)+A (advance (siteNode e.1) e.2,e.2)

def rawMode (u v:Fin 4→ℂ) (e:Link (2*n)) : ℂ := char u e.1*v e.2
def retainedMode (u v:Fin 4→ℂ) (e:Link n) : ℂ :=
  char (sqPhase u) e.1 * (originPhase u*(1+u e.2)*v e.2)

theorem twoHop_mode (u v:Fin 4→ℂ) (hu:∀a,u a^(2*n)=1) (e:Link n) :
    twoHopTangent (rawMode u v) e=retainedMode u v e := by
  simp only [twoHopTangent,rawMode,retainedMode,char_advance u hu,char_odd]
  ring

def grad (u:Fin 4→ℂ) (a:Fin 4) : ℂ := u a-1

theorem same_gradient (u:Fin 4→ℂ) (a:Fin 4) :
    (1+u a)*grad u a=grad (sqPhase u) a := by
  simp [grad,sqPhase]
  ring

end B7ActualDoubledQuadratic
