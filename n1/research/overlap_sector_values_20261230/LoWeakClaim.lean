import LoFirstClaim

/-!
# Weak first derivatives on an invariant family of test vectors
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory MixedVacuum LorentzCorner LorentzGerm
namespace LorentzFirst

/-- Only the test vectors undergo boost differentiation.
A dense family and all its boost translates suffice. -/
def Pairings (T : Theory) (G : ℝ → T.H) (δ : ℝ) : Prop :=
  ∃ S : Set T.H, Dense S ∧ ∀ v ∈ S, ∃ w : T.H,
    HasDerivAt (fun s : ℝ => T.U.lor (boost s) v) w 0 ∧
    ∀ y t : ℝ, |t| < δ →
      HasDerivAt (fun x : ℝ => ⟪T.U.lor (boost y) v,G x⟫_ℂ)
        (-Complex.I * ⟪T.U.lor (boost y) w,G t⟫_ℂ) t

def WeakPatch (T : Theory) (K : ℝ → T.H →L[ℂ] T.H) (F : ℝ → T.H) : Prop :=
  (∀ a, F (a+2*Real.pi) = F a ∨ F (a+2*Real.pi) = -F a) ∧
  ∀ a, ∃ δ : ℝ, 0 < δ ∧ ∃ G : ℝ → T.H, G 0 = F a ∧ Continuous G ∧
    Pairings T G δ ∧ ∀ t : ℝ, |t| < δ → Recenter T K (G t) (F (a+t))

def WeakExtension : Prop :=
  ∀ {T : Theory} {K : ℝ → T.H →L[ℂ] T.H} {F : ℝ → T.H},
    WeakPatch T K F → Patch T K F

def WeakGroup : Prop :=
  ∀ {T : Theory} {K : ℝ → T.H →L[ℂ] T.H} {ι : Type} {v : ι → T.H} {F : ι → ℝ → T.H},
    Heat T K → Dense ((Submodule.span ℂ (Set.range v)) : Set T.H) →
    (∀ i, Recenter T K (v i) (F i 0) ∧ WeakPatch T K (F i)) →
    Invariant T ∧ (Seed T → Covariant T → Central T)

#print axioms LorentzFirst.Pairings
#print axioms LorentzFirst.WeakPatch
#print axioms LorentzFirst.WeakExtension
#print axioms LorentzFirst.WeakGroup
end LorentzFirst
