import XuGap.BufferSymbol
import XuGap.SpectralCells
import XuGap.FourGenerators

/-!
# Spectral multiplier algebra preserving a fixed linear subspace
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} {D : Submodule ℂ H} {f g : FourMomentum → ℂ}

def StableMap (D : Submodule ℂ H) (A : H →L[ℂ] H) : Prop :=
  ∀ x ∈ D, A x ∈ D

def StableSymbol (S : JointSpectrum H) (D : Submodule ℂ H) (f : FourMomentum → ℂ) : Prop :=
  BoundedSymbol f ∧ StableMap D (S.read f)

theorem StableSymbol.const (S : JointSpectrum H) (D : Submodule ℂ H) (c : ℂ) :
    StableSymbol S D (fun _ => c) := by
  refine ⟨⟨measurable_const,‖c‖,fun _ => le_rfl⟩,fun x hx => ?_⟩
  rw [S.constant]
  exact D.smul_mem _ hx

theorem StableSymbol.plus (a : StableSymbol S D f) (b : StableSymbol S D g) :
    StableSymbol S D (fun p => f p + g p) := by
  have e := S.sub (a.1.plus b.1) b.1
  simp only [add_sub_cancel_right] at e
  refine ⟨a.1.plus b.1,fun x hx => ?_⟩
  rw [sub_eq_iff_eq_add.mp e.symm,ContinuousLinearMap.add_apply]
  exact D.add_mem (a.2 x hx) (b.2 x hx)

theorem StableSymbol.times (a : StableSymbol S D f) (b : StableSymbol S D g) :
    StableSymbol S D (fun p => f p * g p) := by
  refine ⟨a.1.product b.1,fun x hx => ?_⟩
  rw [S.mul a.1 b.1]
  exact a.2 _ (b.2 _ hx)

theorem StableSymbol.limit (hd : IsClosed (D : Set H)) {a : ℕ → FourMomentum → ℂ}
    (h : ∀ n, StableSymbol S D (a n)) (hg : BoundedSymbol g)
    {C : ℝ} (hc : ∀ n p, ‖a n p - g p‖ ≤ C)
    (ht : ∀ p, Tendsto (fun n => a n p) atTop (𝓝 (g p))) : StableSymbol S D g :=
  ⟨hg,fun x hx => hd.mem_of_tendsto (S.strong a g (fun n => (h n).1) hg hc ht x)
    (Eventually.of_forall fun n => (h n).2 _ hx)⟩

#print axioms XuGap.StableSymbol.const
#print axioms XuGap.StableSymbol.plus
#print axioms XuGap.StableSymbol.times
#print axioms XuGap.StableSymbol.limit

end XuGap
