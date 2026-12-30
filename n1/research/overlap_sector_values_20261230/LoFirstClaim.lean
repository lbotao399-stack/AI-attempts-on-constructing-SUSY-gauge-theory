import LoGermClaim

/-!
# First-order real conditions on local Euclidean rotations
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory MixedVacuum LorentzCorner LorentzGerm
namespace LorentzFirst

/-- The real rotation derivative determines the boost derivative.
Here rapidity is negated, so the factor is positive i. -/
def Tangent (T : Theory) (G : ℝ → T.H) (x : ℝ) : Prop :=
  ∃ q : T.H, HasDerivAt G q x ∧
    HasDerivAt (fun s : ℝ => T.U.lor (boost (-s)) (G x)) (Complex.I • q) 0

def RealPatch (T : Theory) (K : ℝ → T.H →L[ℂ] T.H) (F : ℝ → T.H) : Prop :=
  (∀ a, F (a+2*Real.pi) = F a ∨ F (a+2*Real.pi) = -F a) ∧
  ∀ a, ∃ δ : ℝ, 0 < δ ∧ ∃ G : ℝ → T.H, G 0 = F a ∧
    ∀ t : ℝ, |t| < δ → Recenter T K (G t) (F (a+t)) ∧ Tangent T G t

def ExtensionClaim : Prop :=
  ∀ {T : Theory} {K : ℝ → T.H →L[ℂ] T.H} {F : ℝ → T.H},
    RealPatch T K F → Patch T K F

def RealGroup : Prop :=
  ∀ {T : Theory} {K : ℝ → T.H →L[ℂ] T.H} {ι : Type} {v : ι → T.H} {F : ι → ℝ → T.H},
    Heat T K → Dense ((Submodule.span ℂ (Set.range v)) : Set T.H) →
    (∀ i, Recenter T K (v i) (F i 0) ∧ RealPatch T K (F i)) →
    Invariant T ∧ (Seed T → Covariant T → Central T)

#print axioms LorentzFirst.Tangent
#print axioms LorentzFirst.RealPatch
#print axioms LorentzFirst.ExtensionClaim
#print axioms LorentzFirst.RealGroup
end LorentzFirst
