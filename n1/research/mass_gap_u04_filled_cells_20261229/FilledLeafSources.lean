import XuGap.FilledLeafWord
import XuGap.FilledNumerator
import XuGap.FilledConstruct

/-!
# Root and action input to the filled torus

No bound on the full word or on its integral occurs in the input.
The local estimates refer to one original set or one evaluated
entry at a time. Choices in the packing may depend on the arguments.
-/

noncomputable section
open LatticeGap GoT LatticeDag.BoundsSplit MeasureTheory
open scoped Classical
namespace XuGap.Filled

variable {S : Scale} {B : Data}

def Actions (P : Plan S B) (k cells N : ℕ) (z : ℂ) : Prop :=
  ∃ (ι E : Type) (_ : NormedAddCommGroup E)
    (Z : Geometry S B.G) (D : ℕ → Sheet (Fin k))
    (s : Finset ι) (x : ι → Entry (Fin k)) (v : Finset ι → ℂ),
    Sources Z P.O D N B.C ∧ Nonempty (Account P D N cells s x) ∧
    OrderedActions E s x 1 (Real.exp (cells * B.u)) v ∧
    z = ∑ a ∈ s.powerset, v a

theorem actions_read {P : Plan S B} {k cells N : ℕ} {z : ℂ}
    (h : z ∈ closure {u | Actions P k cells N u}) : Reading P k cells N 1 z := by
  apply closure_mono _ h
  rintro u ⟨ι,E,inst,Z,D,s,x,v,h,⟨a⟩,hv,rfl⟩
  exact h.read a zero_le_one hv

variable {tr : Trajectory} (D : Notes tr) (u : ℕ → ℕ → ℝ)
    (P : Plan S B) (i H N : ℕ) (w : Word)

def LocalExpansion : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (F : Ω → ℂ),
    IsProbabilityMeasure μ ∧ Integrable F μ ∧
    (Real.exp (-u i N) : ℂ) * wordInt D.R D.z i N w = (∫ y, F y ∂μ) ∧
    ∀ᵐ y ∂μ, F y ∈ closure {v | Actions P w.length ((2*H)^4) N v}

theorem local_representation (h : LocalExpansion D u P i H N w) :
    Representation D.R i N (labels w) (tests w) (shifts D.z i N w) P ((2*H)^4) (u i N) := by
  obtain ⟨Ω,m,μ,F,hμ,hf,he,hy⟩ := h
  rw [word_integral] at he
  exact ⟨Ω,m,μ,F,hμ,hf,he,hy.mono fun _ => actions_read⟩

#print axioms XuGap.Filled.Actions
#print axioms XuGap.Filled.actions_read
#print axioms XuGap.Filled.LocalExpansion
#print axioms XuGap.Filled.local_representation

end XuGap.Filled
