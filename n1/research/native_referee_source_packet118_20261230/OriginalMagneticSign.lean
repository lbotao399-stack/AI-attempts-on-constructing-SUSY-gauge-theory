import OriginalHalfMultipletOrientation
import Lean.Elab.Tactic.Omega
namespace OriginalQuarter
open scoped BigOperators
abbrev GI := GaussianInt
def iG : GI := ⟨0,1⟩
def conjG (z : GI) : GI := ⟨z.re,-z.im⟩
def gG (μ : Fin 4) : Fin 4→Fin 4→GI := ![
  ![![0,0,0,-iG],![0,0,-iG,0],![0,iG,0,0],![iG,0,0,0]],
  ![![0,0,0,-1],![0,0,1,0],![0,1,0,0],![-1,0,0,0]],
  ![![0,0,-iG,0],![0,0,0,iG],![iG,0,0,0],![0,-iG,0,0]],
  ![![0,0,1,0],![0,0,0,1],![1,0,0,0],![0,1,0,0]]] μ
def JG : Fin 4→Fin 4→GI :=
  ![![0,1,0,0],![-1,0,0,0],![0,0,0,1],![0,0,-1,0]]
def chirG : Fin 4→Fin 4→GI := ![![1,0,0,0],![0,1,0,0],![0,0,-1,0],![0,0,0,-1]]
def CG (a b : Fin 4) : GI := -∑ k:Fin 4,JG a k * chirG k b

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Literal U01 antiunitary J·K commutes with all four gamma matrices. -/
theorem original_magnetic_spinJ_antilinear (μ a b : Fin 4) :
    ∑ k:Fin 4,JG a k * conjG (gG μ k b) =
      ∑ k:Fin 4,gG μ a k * JG k b := by
  have h : ∀ (μ a b : Fin 4), ∑ k:Fin 4,JG a k * conjG (gG μ k b) =
      ∑ k:Fin 4,gG μ a k * JG k b := by decide
  exact h μ a b

set_option maxRecDepth 100000 in
/-- Literal old C is real skew, J²=-I, J commutes with grading. -/
theorem original_magnetic_charge_identities (a b : Fin 4) :
    CG b a = - CG a b ∧ conjG (CG a b)=CG a b ∧
    (∑k:Fin 4,JG a k * JG k b) = (if a=b then -1 else 0) ∧
    (∑k:Fin 4,JG a k * chirG k b) = (∑k:Fin 4,chirG a k * JG k b) := by
  have h : ∀(a b:Fin 4), CG b a = - CG a b ∧ conjG (CG a b)=CG a b ∧
    (∑k:Fin 4,JG a k * JG k b) = (if a=b then -1 else 0) ∧
    (∑k:Fin 4,JG a k * chirG k b) = (∑k:Fin 4,chirG a k * JG k b) := by decide
  exact h a b

/-- In spin-major color-minor order, unique six oriented pairs. -/
def pairedSites (j : Fin 12) : Fin 12 := ![0,3,1,4,2,5,6,9,7,10,8,11] j
def cSite (a b : Fin 12) : GI :=
  if a.val % 3 = b.val % 3 then
    CG ⟨a.val/3, by omega⟩ ⟨b.val/3, by omega⟩ else 0
set_option maxRecDepth 100000 in
/-- The unique matching has six inversions, hence even permutation, but
three negative pair entries: literal one-site Pf sign is -1. -/
theorem magnetic_site_matching_sign :
    (∑ a:Fin 12,∑b:Fin 12,if a<b ∧ pairedSites a>pairedSites b then (1:ℕ) else 0)=6 ∧
    (∏ i:Fin 6,cSite (pairedSites ⟨2*i.val,by omega⟩)
                           (pairedSites ⟨2*i.val+1,by omega⟩)) = -1 := by decide

def sitePartner (a : Fin 12) : Fin 12 :=
 ![3,4,5,0,1,2,9,10,11,6,7,8] a
set_option maxRecDepth 100000 in
/-- No matching other than the literal six pairs can contribute. -/
theorem magnetic_site_unique_matching (a b : Fin 12) :
    cSite a b = 0 ↔ b ≠ sitePartner a := by
  have h : ∀(a b:Fin 12), cSite a b = 0 ↔ b ≠ sitePartner a := by decide
  exact h a b
set_option maxRecDepth 100000 in
theorem magnetic_site_pairs_cover : Function.Injective pairedSites := by
  have h : ∀a b, pairedSites a = pairedSites b → a=b := by decide
  exact h
#print axioms original_magnetic_spinJ_antilinear
#print axioms original_magnetic_charge_identities
#print axioms magnetic_site_matching_sign
#print axioms magnetic_site_unique_matching
#print axioms magnetic_site_pairs_cover
end OriginalQuarter
