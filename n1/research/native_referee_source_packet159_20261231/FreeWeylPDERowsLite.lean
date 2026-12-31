import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Exact finite coefficient certificate for the old Weyl differential
frame. Integer-scaled identity avoids complex division and native_decide.
This is an isolated Lean 4.32 arithmetic check, not full upstream 4.19 replay. -/
open Matrix
open scoped BigOperators Matrix
namespace FreeWeylPDERowsLite
abbrev Z := Zsqrtd (-1)
def I : Z := ⟨0,1⟩
def eps : Matrix (Fin 2) (Fin 2) Z := !![0,1;-1,0]
def p (μ i : Fin 4) : Z := if μ=i then 1 else 0
def x (c j : Fin 6) : Z := if c=j then 1 else 0

def K2 (μ : Fin 4) : Matrix (Fin 2) (Fin 2) Z :=
  !![I*p μ 0+p μ 1, -I*p μ 2+p μ 3;
     -I*p μ 2-p μ 3, -I*p μ 0+p μ 1]
def L (c : Fin 6) : Matrix (Fin 2) (Fin 2) Z := !![x c 0,x c 1;x c 1,x c 2]
def R (c : Fin 6) : Matrix (Fin 2) (Fin 2) Z := !![x c 3,x c 4;x c 4,x c 5]
def F (c : Fin 6) : Matrix (Fin 4) (Fin 4) Z :=
  let a := -2*I*(x c 1+x c 4)
  let b := x c 0+x c 2+x c 3+x c 5
  let d := -I*(x c 0-x c 2-x c 3+x c 5)
  let e := I*(x c 0-x c 2+x c 3-x c 5)
  let f := x c 0+x c 2-x c 3-x c 5
  let g := 2*I*(x c 1-x c 4)
  !![0,a,b,d; -a,0,e,f; -b,-e,0,g; -d,-f,-g,0]

def bia (μ : Fin 4) (c : Fin 6) (i j k : Fin 4) : Z :=
  p μ i*F c j k+p μ j*F c k i+p μ k*F c i j

def A (μ : Fin 4) (c : Fin 6) : Fin 8 → Z :=
  ![F c μ 0,F c μ 1,F c μ 2,F c μ 3,
     bia μ c 0 1 2,bia μ c 0 1 3,bia μ c 0 2 3,bia μ c 1 2 3]
def B2 (μ : Fin 4) (c : Fin 6) : Fin 8 → Z :=
  let a := (K2 μ)ᵀ*eps*L c
  let b := -(K2 μ*eps*R c)
  ![a 0 0,a 0 1,a 1 0,a 1 1,b 0 0,b 0 1,b 1 0,b 1 1]
def U8 : Matrix (Fin 8) (Fin 8) Z :=
  !![-I,-1,0,0,0,0,1,-I;
     0,0,I,1,-1,I,0,0;
     0,0,I,-1,1,I,0,0;
     I,-1,0,0,0,0,1,I;
     I,1,0,0,0,0,1,-I;
     0,0,-I,1,1,I,0,0;
     0,0,-I,-1,-1,I,0,0;
     -I,1,0,0,0,0,1,I]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
 theorem coefficientIdentity : ∀ (q : Fin 8) (μ : Fin 4) (c : Fin 6),
    4 * B2 μ c q = ∑ j : Fin 8, U8 q j * A μ c j := by decide

#print axioms FreeWeylPDERowsLite.coefficientIdentity
end FreeWeylPDERowsLite
