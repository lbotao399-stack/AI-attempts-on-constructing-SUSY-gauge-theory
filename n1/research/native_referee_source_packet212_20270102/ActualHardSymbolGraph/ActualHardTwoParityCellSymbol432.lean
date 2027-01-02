import ActualOrdinaryRegularDualColumnSymbol432
import Mathlib.Tactic

/-! Actual hard-two translated parity cell, finite physical Schur.
Fine relative tree deletes its 15 actual internal edges and four
actual second designated crossing edges. Gauge periodic Bloch
phases, true 16-cell counting, no hard noise. Source-only finite
symbol producer; analytic gap and chain identity proof remain
actual source obligations, not assumed alternate matrix. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

abbrev HardResidue:=Fin 4→Fin 2
abbrev HardFineLink:=HardResidue×Fin 4
abbrev HardFineFace (r:ℕ):=HardResidue×HistFace r

def hardToggle (ε:HardResidue)(i:Fin 4):HardResidue:=
  Function.update ε i (if ε i=0 then 1 else 0)

/-- Physical x=2y+1+ε; second parity edge crosses to coarse y+e_i. -/
def hardDelta (p:HistMomentum)(i:Fin 4)(ε η:HardResidue):ℂ:=
  (if η=hardToggle ε i then
     if ε i=0 then 1 else Complex.exp (Complex.I*p i) else 0)-
    (if η=ε then 1 else 0)

def hardFineD0 (p:HistMomentum):Matrix HardFineLink HardResidue ℂ:=
  fun e η=>hardDelta p e.2 e.1 η

def hardFineD1 (p:HistMomentum):Matrix (HardFineFace 2) HardFineLink ℂ:=
  fun e l=>∑a∈e.2.val,if e.2.val.erase a={l.2} then
    (-1:ℂ)^((e.2.val.filter (fun b=>b<a)).card)*hardDelta p a e.1 l.1 else 0

def hardFineDnext (r:ℕ)(p:HistMomentum):Matrix (HardFineFace (r+1)) (HardFineFace r) ℂ:=
  fun e f=>∑a∈e.2.val,if e.2.val.erase a=f.2.val then
    (-1:ℂ)^((e.2.val.filter (fun b=>b<a)).card)*hardDelta p a e.1 f.1 else 0

/-- Genuine hard chain map: Q2 is the literal four tile sum,
Q1 the literal pair of designated stored edges. -/
def hardQFace (r:ℕ):Matrix (HistFace r) (HardFineFace r) ℂ:=
  fun I e=>if I=e.2 ∧ ∀i:Fin 4,i∉I.val→e.1 i=0 then 1 else 0

def hardEFace (r:ℕ)(p:HistMomentum):Matrix (HardFineFace r) (HistFace r) ℂ:=
  fun e J=>if e.2=J then (2:ℂ)⁻¹^r*
    ∏i:Fin 4,if i∈J.val ∨ e.1 i=0 then 1
      else (1+Complex.exp (Complex.I*p i))/2 else 0

def hardQ1:Matrix (Fin 4) HardFineLink ℂ:=
  fun j e=>if e.2=j ∧ ∀i:Fin 4,i≠j→e.1 i=0 then 1 else 0

def hardE1 (p:HistMomentum):Matrix HardFineLink (Fin 4) ℂ:=
  fun e j=>if e.2=j then (1/2:ℂ)*
    ∏i:Fin 4,if i=j ∨ e.1 i=0 then 1
      else (1+Complex.exp (Complex.I*p i))/2 else 0

def hardQ0:Matrix Unit HardResidue ℂ:=fun _ ε=>if ε=0 then 1 else 0

def hardE0 (p:HistMomentum):Matrix HardResidue Unit ℂ:=
  fun ε _=>∏i:Fin 4,if ε i=0 then 1 else (1+Complex.exp (Complex.I*p i))/2

/-- Actual internal rooted tree: highest odd child predecessor. -/
def hardTreePred (e:HardFineLink):Prop:=
  e.1 e.2=0 ∧ ∀ i : Fin 4, e.2 < i → e.1 i = 0

/-- Actual second designated crossing at the single odd bit on
its own axis. First designated edge belongs to internal tree. -/
def hardSecondCrossing (e:HardFineLink):Prop:=
  e.1 e.2=1 ∧ ∀i:Fin 4,i≠e.2→e.1 i=0

local instance (e:HardFineLink):Decidable (hardTreePred e):=Classical.propDecidable _
local instance (e:HardFineLink):Decidable (hardSecondCrossing e):=Classical.propDecidable _

abbrev ActualHardFreeLink:={e:HardFineLink//¬hardTreePred e∧¬hardSecondCrossing e}

def hardFreeInclude:Matrix HardFineLink ActualHardFreeLink ℂ:=
  fun e f=>if e=f.val then 1 else 0

def hardRelativeD (p:HistMomentum):Matrix (HardFineFace 2) ActualHardFreeLink ℂ:=
  hardFineD1 p*hardFreeInclude

def hardRelativeDstar (p:HistMomentum):Matrix ActualHardFreeLink (HardFineFace 2) ℂ:=
  (hardRelativeD (-p))ᵀ

/-- True physical relative orthogonal projector on the constrained
tree slice at real p and analytic continuation on admitted strip.
Not an arbitrary independently supplied D or P. -/
def hardRelProj (p:HistMomentum):Matrix (HardFineFace 2) (HardFineFace 2) ℂ:=
  1-hardRelativeD p*(hardRelativeDstar p*hardRelativeD p)⁻¹*hardRelativeDstar p

def hardLsymbol (p:HistMomentum):Matrix (HardFineFace 2) (HistFace 2) ℂ:=
  hardRelProj p*hardEFace 2 p

def hardAltMetric (p:HistMomentum):Matrix (HistFace 2) (HistFace 2) ℂ:=
  (hardLsymbol (-p))ᵀ*hardLsymbol p

/-- Tree path to ε adds odd bits in increasing axis order, so every
predecessor uses the actual internal tree edge above. -/
def hardTreePrefix (ε:HardResidue)(μ:Fin 4):HardResidue:=
  fun j=>if j<μ then ε j else 0

def hardTreePotential (p:HistMomentum):Matrix HardResidue (Fin 4) ℂ:=
  fun ε j=>-∑μ:Fin 4,if ε μ=1 then hardE1 p (hardTreePrefix ε μ,μ) j else 0

def hardE1tree (p:HistMomentum):Matrix HardFineLink (Fin 4) ℂ:=
  hardE1 p+hardFineD0 p*hardTreePotential p

/-- Actual constrained stationary no-noise hard A_h in the actual
tree slice, not a replacement coarse Wilson law. -/
def actualHardA0tree (p:HistMomentum):Matrix HardFineLink (Fin 4) ℂ:=
  hardE1tree p-hardFreeInclude*(hardRelativeDstar p*hardRelativeD p)⁻¹*
    hardRelativeDstar p*hardFineD1 p*hardE1tree p

def actualHardPhysicalSchur (p:HistMomentum):Matrix (Fin 4) (Fin 4) ℂ:=
  histD1star p*hardAltMetric p*histD1 p

end Step17Source.Occupied.HardTwo
