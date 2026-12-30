import LoWeakClaim

/-!
# Euclidean reflection on a total set of analytic tests
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory MixedVacuum LorentzCorner LorentzGerm
namespace LorentzReflect

/-- A test vector has a local complex orbit. Its real displacement can be
transferred to the moving word. The radius may depend on the test. -/
def Test (T : Theory) (G : ℝ → T.H) (δ : ℝ) (v : T.H) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ V : ℂ → T.H, DifferentiableOn ℂ V (Metric.ball 0 r) ∧
    (∀ y : ℝ, |y| < r → V (-(y:ℂ) * Complex.I) = T.U.lor (boost y) v) ∧
    ∀ s : ℝ, |s| < r → ∀ t : ℝ, |t| < δ → |t+s| < δ →
      ⟪G t,V s⟫_ℂ = ⟪G (t+s),v⟫_ℂ

def Reflects (T : Theory) (G : ℝ → T.H) (δ : ℝ) : Prop :=
  Dense ((Submodule.span ℂ {v | Test T G δ v}) : Set T.H)

def ReflectPatch (T : Theory) (K : ℝ → T.H →L[ℂ] T.H) (F : ℝ → T.H) : Prop :=
  (∀ a, F (a+2*Real.pi) = F a ∨ F (a+2*Real.pi) = -F a) ∧
  ∀ a, ∃ δ : ℝ, 0 < δ ∧ ∃ G : ℝ → T.H, G 0 = F a ∧ Continuous G ∧
    Reflects T G δ ∧ ∀ t : ℝ, |t| < δ → Recenter T K (G t) (F (a+t))

def PairingsClaim : Prop :=
  ∀ {T : Theory} {G : ℝ → T.H} {δ : ℝ}, Reflects T G δ → LorentzFirst.Pairings T G δ

def ReflectExtension : Prop :=
  ∀ {T : Theory} {K : ℝ → T.H →L[ℂ] T.H} {F : ℝ → T.H},
    ReflectPatch T K F → Patch T K F

def ReflectGroup : Prop :=
  ∀ {T : Theory} {K : ℝ → T.H →L[ℂ] T.H} {ι : Type} {v : ι → T.H} {F : ι → ℝ → T.H},
    Heat T K → Dense ((Submodule.span ℂ (Set.range v)) : Set T.H) →
    (∀ i, Recenter T K (v i) (F i 0) ∧ ReflectPatch T K (F i)) →
    Invariant T ∧ (Seed T → Covariant T → Central T)

#print axioms LorentzReflect.Test
#print axioms LorentzReflect.Reflects
#print axioms LorentzReflect.ReflectPatch
#print axioms LorentzReflect.PairingsClaim
#print axioms LorentzReflect.ReflectExtension
#print axioms LorentzReflect.ReflectGroup
end LorentzReflect
