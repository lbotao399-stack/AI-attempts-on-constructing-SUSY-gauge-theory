import TargetFree.SixTests
import TargetFree.Rectangle

/-! All rows have one left spectator. The same reference and lattice array are used in every entry. -/

namespace TargetFree
open TargetLabelMotion
open Matrix Complex TargetReconstruction Paper
open scoped ComplexConjugate
noncomputable section

open Filter
open scoped Topology

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
variable {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W : Word X.R → ℂ}
variable {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {ι : Bare →ₗ[ℂ] X.R}
  {ref : (Field → ℂ) →ₗ[ℂ] Bare}

def pureSlots {F G : Tests} (sep : ∀ i j, Separated (F i) (G j))
    (u : Panel → Bare) (j : GroupIndex) (i : Panel) : Slot Bare :=
  lastSlot (sep i.1 j) (u i)

theorem pure_fill {F G : Tests} (sep : ∀ i j, Separated (F i) (G j))
    (u : Panel → Bare) (j : GroupIndex) (i : Panel) (v : Bare) :
    (pureSlots sep u j i).fill v = [(u i,F i.1),(v,G j)] := rfl

variable {R : Type} [AddCommGroup R]
def leftValues (D : Word R → ℂ) (m : Bare → R) (F : Tests) (u : Panel → Bare) : Panel → ℂ :=
  fun i => D [(m (u i),F i.1)]

def rightValues (D : Word R → ℂ) (m : Bare → R) (G : Tests) (v : Labels → Bare) : Panel → ℂ :=
  fun j => D [(m (v j.2),G j.1)]

def rawPairs (D : Word R → ℂ) (m : Bare → R) (F G : Tests) (u : Panel → Bare)
    (v : Labels → Bare) : Matrix Panel Panel ℂ :=
  Matrix.of fun i j => D [(m (u i),F i.1),(m (v j.2),G j.1)]

def subtracted (D : Word R → ℂ) (m : Bare → R) (F G : Tests) (u : Panel → Bare)
    (v : Labels → Bare) (a b : Panel → ℂ) : Matrix Panel Panel ℂ :=
  corrected (rawPairs D m F G u v) (leftValues D m F u) (rightValues D m G v) a b

variable {F G : Tests} {u : Panel → Bare} {A : Matrix Labels Labels ℂ}

def bareRows (W : Word R → ℂ) (m : Bare → R) (sep : ∀ i j, Separated (F i) (G j))
    (u : Panel → Bare) (j : GroupIndex) :
    profiles W →ₗ[ℂ] (Panel → ℂ) where
  toFun v i := v.val (lastSlot (sep i.1 j) (m (u i)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def connectedRows (W : Word R → ℂ) (m : Bare → R) (sep : ∀ i j, Separated (F i) (G j))
    (u : Panel → Bare) (j : GroupIndex) :
    profiles W →ₗ[ℂ] (Panel → ℂ) :=
  LinearMap.pi fun i => row W (sep i.1 j) (m (u i))

theorem restore (hc : IsCutoff c) (hp : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (mono : StrictMono φ) (hn : NullReference X ι c β ref)
    (Q : profiles W →ₗ[ℂ] (Panel → ℂ))
    (h : Function.Injective
      (Matrix.of fun i l => Q (projection hc hp hS hW
        (ι (change (columns ref spinPair) A l))) i).mulVec) :
    LinearIndependent ℂ (fun l : Index => Q (projection hc hp hS hW (X.b (unit l)))) ∧
      IsUnit A := by
  let T := Q.comp ((projection hc hp hS hW).comp ι)
  obtain ⟨li,ha⟩ := unmix_long T (columns ref spinPair) A h
  refine ⟨?_,ha⟩
  simp only [projected hc hp hS hW mono hn]
  exact keep_target ref spinPair T li

end
end TargetFree

#print axioms TargetFree.pureSlots
#print axioms TargetFree.pure_fill
#print axioms TargetFree.leftValues
#print axioms TargetFree.rightValues
#print axioms TargetFree.rawPairs
#print axioms TargetFree.subtracted
#print axioms TargetFree.bareRows
#print axioms TargetFree.connectedRows
#print axioms TargetFree.restore
