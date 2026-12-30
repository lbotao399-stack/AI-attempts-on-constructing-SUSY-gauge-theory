import XuGap.FilledPoint

/-!
# Pointwise readings, including limits of finite calculations

Each point may have its own supports, signs, order and truncations.
Only the calendar, intensive constants and choice of radius are
common. No bound on the value of a filled coefficient is an input.
-/

noncomputable section
open Real
open scoped Classical
namespace XuGap.Filled

variable {S : Scale} {B : Data} {W : Type} [NormedAddCommGroup W]

/-- Exact finite expansion at the prescribed label degree. All
indices for charges and signs can be chosen after the arguments. -/
def FiniteReading (P : Plan S B) (k cells N : ℕ) (Y : ℝ) (z : W) : Prop :=
  ∃ (ι : Type) (D : ℕ → Sheet (Fin k)) (s : Finset ι)
    (x : ι → Entry (Fin k)) (v : Finset ι → W),
    Inputs S P.O D N B.G B.C ∧ Nonempty (Account P D N cells s x) ∧
      Terms s x k (Y * exp (cells * B.u)) v ∧ z = ∑ a ∈ s.powerset, v a

def Reading (P : Plan S B) (k cells N : ℕ) (Y : ℝ) (z : W) : Prop :=
  z ∈ closure {w : W | FiniteReading P k cells N Y w}

variable {P : Plan S B} {k cells N : ℕ} {Y : ℝ} {z : W}

theorem FiniteReading.read (h : FiniteReading P k cells N Y z) :
    Reading P k cells N Y z := subset_closure h

theorem FiniteReading.norm_le (h : FiniteReading P k cells N Y z)
    (ht : B.t ≤ N) (hk : k ≤ B.k * cells) (hy : 0 ≤ Y) :
    ‖z‖ ≤ Y * P.base ^ cells := by
  obtain ⟨ι,D,s,x,v,H,⟨A⟩,hv,rfl⟩ := h
  exact A.filled H ht hk hy hv

theorem Reading.norm_le (h : Reading P k cells N Y z)
    (ht : B.t ≤ N) (hk : k ≤ B.k * cells) (hy : 0 ≤ Y) :
    ‖z‖ ≤ Y * P.base ^ cells := by
  have hc : IsClosed {w : W | ‖w‖ ≤ Y * P.base ^ cells} :=
    isClosed_le continuous_norm continuous_const
  exact closure_minimal
    (fun w (hw : FiniteReading P k cells N Y w) => hw.norm_le ht hk hy) hc h

#print axioms XuGap.Filled.FiniteReading
#print axioms XuGap.Filled.Reading
#print axioms XuGap.Filled.FiniteReading.read
#print axioms XuGap.Filled.FiniteReading.norm_le
#print axioms XuGap.Filled.Reading.norm_le

end XuGap.Filled
