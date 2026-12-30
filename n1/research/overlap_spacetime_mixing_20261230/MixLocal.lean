import GoT.Defs

/-!
# The compact polynomial algebra and its weak clustering statement
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
namespace SpacetimeMixing
variable {T : Theory} {ι : Type} {F : Filter ι} {X : ι → E4}

def word (T : Theory) (l : List (T.L × Test)) : Module.End ℂ T.U.smooth :=
  (l.map fun a => T.field a.1 a.2).prod

def CompactWord (l : List (T.L × Test)) : Prop :=
  ∀ a ∈ l, HasCompactSupport a.2

def localPoly (T : Theory) : Submodule ℂ (Module.End ℂ T.U.smooth) :=
  Submodule.span ℂ {A | ∃ l : List (T.L × Test), CompactWord (T := T) l ∧ A = word T l}

def shifted (T : Theory) (A : Module.End ℂ T.U.smooth) (x : E4) (v : T.U.smooth) :
    T.U.smooth :=
  let u : T.U.smooth := ⟨T.U.trans (-x) v, PoincareRep.trans_mem v.2 (-x)⟩
  ⟨T.U.trans x (A u), PoincareRep.trans_mem (A u).2 x⟩

def Cluster (T : Theory) (A : Module.End ℂ T.U.smooth) (v w : T.U.smooth)
    (F : Filter ι) (X : ι → E4) : Prop :=
  Tendsto (fun i => ⟪(w : T.H),(shifted T A (X i) v : T.H)⟫_ℂ) F
    (𝓝 (⟪(T.Ω : T.H),(A T.Ω : T.H)⟫_ℂ * ⟪(w : T.H),(v : T.H)⟫_ℂ))

def LocalClaim : Prop :=
  ∀ {T : Theory}, SYM T → ∀ {ι : Type} {F : Filter ι} {X : ι → E4},
    Tendsto (fun i => √(spaceSq (X i)) - |X i 0|) F atTop →
    ∀ A ∈ localPoly T, ∀ v w : T.U.smooth, Cluster T A v w F X

#print axioms SpacetimeMixing.word
#print axioms SpacetimeMixing.CompactWord
#print axioms SpacetimeMixing.localPoly
#print axioms SpacetimeMixing.shifted
#print axioms SpacetimeMixing.Cluster
#print axioms SpacetimeMixing.LocalClaim
end SpacetimeMixing
