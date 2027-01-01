import ActualPhysicalLaurentExteriorLift432
import ActualLaurentDependentSwap432

noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators

/-- Complete numbered alternating exterior type roster at
n=k+1 coupled momenta. Other finite color/type args can be
fixed pointwise. This is the actual pre-period Laurent array. -/
abbrev ActualStationaryTensorExterior432 (k:ℕ) :=
  ActualStationaryLaurentExponent432 k→(Fin (k+1)→Finset (Fin 4))→ℝ

/-- Lift the physical exterior slot s in the actual independent
Laurent variable group g. Passive numbered slots are untouched. -/
def actualTensorExteriorLiftAt432 {k:ℕ}(g:Fin k)(s:Fin (k+1))
    (C:ActualStationaryTensorExterior432 k):ActualStationaryTensorExterior432 k:=
  fun n S=>actualPhysicalLaurentLift432 g
    (fun a T=>C a (Function.update S s T)) n (S s)

def actualTensorExteriorContractAt432 {k:ℕ}(g:Fin k)(s:Fin (k+1))
    (C:ActualStationaryTensorExterior432 k):ActualStationaryTensorExterior432 k:=
  fun n S=>actualPhysicalLaurentContract432 g
    (fun a T=>C a (Function.update S s T)) n (S s)

/-- Exact multiply by q_dep in axis j: dependent momentum
is product of active independent groups inverse, so coefficient
of the inverse product at n reads n+1 in all active groups.
Inactive restricted groups remain unchanged. -/
def actualTensorDependentShift432 {k:ℕ}(active:Finset (Fin k))
    (n:ActualStationaryLaurentExponent432 k)(j:Fin 4):
    ActualStationaryLaurentExponent432 k:=
  fun r=>n r+if r.1∈active ∧ r.2=j then 1 else 0

def actualTensorDependentContract432 {k:ℕ}(active:Finset (Fin k))
    (C:ActualStationaryTensorExterior432 k):ActualStationaryTensorExterior432 k:=
  fun n S=>let s:=Fin.last k
    ∑ j∈Finset.univ.filter (fun j:Fin 4=>j∉S s),
      let ext:=Function.update S s (insert j (S s))
      (-1:ℝ)^(((S s).filter (fun i=>i<j)).card)*
        (C (actualTensorDependentShift432 active n j) ext-C n ext)

/-- Original dependent-variable substitution on a chosen
active subset; pivot variable is replaced by the dependent one.
Inactive groups (after Hadamard evaluation) are preserved. -/
def actualTensorDependentSwap432 {k:ℕ}(active:Finset (Fin k))(pivot:Fin k)
    (n:ActualStationaryLaurentExponent432 k):ActualStationaryLaurentExponent432 k:=
  fun r=>if r.1∈active then
      if r.1=pivot then -n r
      else n r-n (pivot,r.2)
    else n r

theorem actualTensorDependentSwapInvol432 {k:ℕ}
    (active:Finset (Fin k))(pivot:Fin k)(hp:pivot∈active)
    (n:ActualStationaryLaurentExponent432 k):
    actualTensorDependentSwap432 active pivot (actualTensorDependentSwap432 active pivot n)=n:=by
  funext r
  by_cases hr:r.1∈active
  · by_cases h:r.1=pivot
    · simp [actualTensorDependentSwap432,hp,hr,h]
    · simp [actualTensorDependentSwap432,hr,h,hp] <;> abel
  · simp [actualTensorDependentSwap432,hr]

/-- True dependent exterior lift: substitute the chosen active
pivot to the dependent variable, lift physical final exterior
slot while leaving its NUMBER unchanged, then reverse exponent
substitution. No false commute with independently coupled slots. -/
def actualTensorDependentLift432 {k:ℕ}(active:Finset (Fin k))(pivot:Fin k)
    (C:ActualStationaryTensorExterior432 k):ActualStationaryTensorExterior432 k:=
  fun n S=>
    actualTensorExteriorLiftAt432 pivot (Fin.last k)
      (fun a T=>C (actualTensorDependentSwap432 active pivot a) T)
      (actualTensorDependentSwap432 active pivot n) S

/-- Actual evaluation at one for a specified independent
momentum group (zero all four exponents and re-sum every old
exponent). Positive width absolute convergence still required. -/
def actualTensorEvaluateGroup432 {k:ℕ}(g:Fin k)
    (C:ActualStationaryTensorExterior432 k):ActualStationaryTensorExterior432 k:=
  fun n S=>if ∀j:Fin 4,n (g,j)=0 then
      ∑' w:Fin 4→ℤ,C (fun r=>if r.1=g then w r.2 else n r) S
    else 0

/-- Actual native literal C3 coupled lift sequence in physical
slot order 0,1,2. The output reconstructs the original closed
three-link tensor only under the true universal closure and
absolute source proof; no arbitrary finite mesh fitting. -/
def actualStationaryC3CoupledLaurentLift432
    (C:ActualStationaryTensorExterior432 2):ActualStationaryTensorExterior432 2:=
  let all:Finset (Fin 2):=Finset.univ
  let reduced:Finset (Fin 2):={0}
  let a:=actualTensorDependentLift432 all 1 C
  let b:=actualTensorExteriorContractAt432 1 1 a
  let c:=actualTensorDependentLift432 all 1 b
  let c0:=actualTensorEvaluateGroup432 1 c
  let e:=actualTensorDependentLift432 reduced 0 c0
  let f:=actualTensorExteriorLiftAt432 1 1
    (fun n S=>c n S-actualTensorDependentContract432 all e n S)
  let v:=fun n S=>a n S-actualTensorDependentContract432 all f n S
  actualTensorExteriorLiftAt432 1 1 (actualTensorExteriorLiftAt432 0 0 v)

/-- Actual native C4 sequence: restricted dependent lift on
z1,z2 with z3=1, preserve physical slot numbers throughout. -/
def actualStationaryC4CoupledLaurentLift432
    (C:ActualStationaryTensorExterior432 3):ActualStationaryTensorExterior432 3:=
  let all:Finset (Fin 3):=Finset.univ
  let reduced:Finset (Fin 3):={0,1}
  let a:=actualTensorDependentLift432 all 2 C
  let b:=actualTensorExteriorContractAt432 2 2 a
  let c:=actualTensorDependentLift432 all 2 b
  let c0:=actualTensorEvaluateGroup432 2 c
  let e:=actualTensorDependentLift432 reduced 1 c0
  let f:=actualTensorExteriorLiftAt432 2 2
    (fun n S=>c n S-actualTensorDependentContract432 all e n S)
  let v:=fun n S=>a n S-actualTensorDependentContract432 all f n S
  actualTensorExteriorLiftAt432 2 2
    (actualTensorExteriorLiftAt432 1 1 (actualTensorExteriorLiftAt432 0 0 v))

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualTensorDependentSwapInvol432
