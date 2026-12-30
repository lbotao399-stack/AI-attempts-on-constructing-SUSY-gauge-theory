import GthTop

/-!
# Projections of the moving subspaces and the shell matrix
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory GoT.WardLib.UnitaryMean LatticeGap LatticeDag LatticeDag.RingSplit Module
namespace FrameRotation

open LatticeDag.RingSplit.FreeModel

variable {V W H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

def proj (K : Submodule ℂ V) : Module.End ℂ V :=
  K.subtype.comp K.orthogonalProjection.toLinearMap

def discrepancy (K : Submodule ℂ V) (L : Submodule ℂ W) (D : Submodule ℂ H)
    (B : V →ₗ[ℂ] W →ₗ[ℂ] H) : V →ₗ[ℂ] W →ₗ[ℂ] H :=
  (B.compl₁₂ (proj K) (proj L)).compr₂ (1 - proj D)

def Vanishing (K : ℕ → Submodule ℂ V) (L : ℕ → Submodule ℂ W) (D : ℕ → Submodule ℂ H)
    (B : V →ₗ[ℂ] W →ₗ[ℂ] H) : Prop :=
  ∀ j k, Tendsto (fun i => discrepancy (K i) (L i) (D i) B (basis V j) (basis W k))
    atTop (𝓝 0)

variable {T : Theory}

def part (F : Frame freeM T) (N : ℕ) (K : Submodule ℂ T.L) (i : ℕ) : Submodule ℂ (freeM.X N) :=
  (K.comap (T.dim N).subtype).map (F.J N i).toLinearMap

def variation (T : Theory) (n : ℕ) : Submodule ℂ T.L := (T.dim n).map (T.δb 0)

def sourceLine (T : Theory) (S : T.L) : Submodule ℂ T.L :=
  Submodule.span ℂ ({T.δb 0 S} : Set T.L)

def allowed (F : Frame freeM T) (a : ℕ) (S : T.L) : Prop :=
  S ∈ T.dim a ∧ (∃ p : ℂ, T.rot (-1,-1) S = p • S) ∧ T.δb 0 S ≠ 0 ∧
    ∃ C : ℝ, ∀ i (S' : T.dim a) (E' : T.dim (a+1)), (S' : T.L) = S → (E' : T.L) = T.δb 0 S →
      ‖F.J a i S'‖ ≤ C * F.r i ^ (-(1/2) + 4/100 : ℝ) * ‖F.J (a+1) i E'‖

def ShellEntries (F : Frame freeM T) : Prop :=
  ∀ m a b n : ℕ, n + 1 + 5 + 2 * m = a + 1 + b →
    ∀ g : MvPolynomial (Fin 2) ℂ, g.IsHomogeneous m → ∀ S, allowed F a S →
    Vanishing (part F (a+1) (sourceLine T S)) (part F b (LinearMap.ker (T.δb 0)))
      (part F (n+1) (variation T n)) (freeM.br g (a+1) b (n+1))

#print axioms FrameRotation.proj
#print axioms FrameRotation.discrepancy
#print axioms FrameRotation.Vanishing
#print axioms FrameRotation.part
#print axioms FrameRotation.variation
#print axioms FrameRotation.sourceLine
#print axioms FrameRotation.allowed
#print axioms FrameRotation.ShellEntries
end FrameRotation
