import GoT.Defs

/-!
# Cyclicity in norm and simultaneous approximation by momentum polynomials
-/
noncomputable section
open scoped Convolution ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
open GoT GoT.Theory
namespace LocalCore
variable {T : Theory} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : Type} [Fintype ι]

def Stable (U : PoincareRep H) (W : Submodule ℂ U.smooth) : Prop :=
  ∀ v ∈ W, ∀ y, (⟨U.trans y v,PoincareRep.trans_mem v.2 y⟩ : U.smooth) ∈ W

def Total (U : PoincareRep H) (W : Submodule ℂ U.smooth) : Prop :=
  Dense (U.smooth.subtype '' (W : Set U.smooth))

def Joint : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : PoincareRep H) (W : Submodule ℂ U.smooth), Stable U W → Total U W →
    ∀ {ι : Type} [Fintype ι] (A : ι → Module.End ℂ U.smooth),
      (∀ i, A i ∈ Algebra.adjoin ℂ (Set.range U.P)) →
      ∀ v : U.smooth, ∀ ε : ℝ, 0 < ε →
        ∃ w ∈ W, ∀ i, ‖(A i (v-w) : H)‖ < ε

structure Translations (T : Theory) : Prop where
  vacuum_trans : ∀ x, T.U.trans x T.Ω = T.Ω
  field_trans : ∀ V y (h h' : Test), (∀ x, h' (x + y) = h x) → ∀ v : T.U.smooth,
    T.U.trans y (T.field V h v) =
      (T.field V h' ⟨T.U.trans y v, PoincareRep.trans_mem v.2 y⟩ : T.H)

def Cyclic : Prop :=
  ∀ {T : Theory}, Translations T → Total T.U T.localVectors →
    ∀ v k, ∀ s > 0, ∃ w ∈ T.localVectors,
      ‖(T.U.energy k (v - w) : T.H)‖ < s

#print axioms LocalCore.Stable
#print axioms LocalCore.Total
#print axioms LocalCore.Joint
#print axioms LocalCore.Translations
#print axioms LocalCore.Cyclic
end LocalCore
