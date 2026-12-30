import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Continuous

open Set
open scoped InnerProductSpace
namespace DotD12Extension

variable {K H W : Type*}
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [AddCommGroup W] [Module ℂ W]

/-- A continuous operator on the original Hilbert space is uniquely
determined by the dense cyclic word evaluation. -/
theorem ext_cyclic (eval : W →ₗ[ℂ] H) (hd : DenseRange eval)
    (X Y : H →L[ℂ] H) (h : ∀ w, X (eval w) = Y (eval w)) : X = Y := by
  ext v
  have hmem : ∀ x ∈ Set.range eval, X x = Y x := by
    intro x hx
    obtain ⟨w, rfl⟩ := hx
    exact h w
  exact hd.induction hmem (isClosed_eq X.continuous Y.continuous) v

/-- The multiplication law of Sectors Theorem 2(b) follows on the
original cyclic words from the actual ground restriction and word
commutation at the shifted vacuum. A word need not be globally bounded. -/
theorem extension_mul (eval : W →ₗ[ℂ] H) (hd : DenseRange eval)
    (J : K →L[ℂ] H) (ω : K) (A : W → H → H)
    (x y : K →L[ℂ] K) (X Y XY : H →L[ℂ] H)
    (hY : ∀ w, Y (eval w) = A w (J (y ω)))
    (hXY : ∀ w, XY (eval w) = A w (J ((x*y) ω)))
    (hground : ∀ v, X (J v) = J (x v))
    (hcomm : ∀ w, X (A w (J (y ω))) = A w (X (J (y ω)))) :
    X * Y = XY := by
  apply ext_cyclic eval hd
  intro w
  change X (Y (eval w)) = XY (eval w)
  rw [hY, hcomm, hground, hXY]
  rfl

/-- Original compressed pairing equality determines the adjoint of
the extended multiplier; the compressed pairing may be nonpositive. -/
theorem extension_adjoint (eval : W →ₗ[ℂ] H) (hd : DenseRange eval)
    (ω : K) (x : K →L[ℂ] K) (X Xadj : H →L[ℂ] H)
    (C : W → W → K →L[ℂ] K)
    (hread : ∀ u v, ⟪eval u, X (eval v)⟫_ℂ = ⟪ω, C u v (x ω)⟫_ℂ)
    (hreadAdj : ∀ u v, ⟪Xadj (eval u), eval v⟫_ℂ = ⟪x.adjoint ω, C u v ω⟫_ℂ)
    (hcomm : ∀ u v, Commute (C u v) x) :
    X.adjoint = Xadj := by
  apply ext_cyclic eval hd
  intro u
  apply ext_inner_right ℂ
  intro v
  have hclosed : IsClosed {v : H | ⟪X.adjoint (eval u), v⟫_ℂ = ⟪Xadj (eval u), v⟫_ℂ} :=
    isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
  have hmem : ∀ w ∈ Set.range eval,
      ⟪X.adjoint (eval u), w⟫_ℂ = ⟪Xadj (eval u), w⟫_ℂ := by
    intro w hw
    obtain ⟨b, rfl⟩ := hw
    rw [X.adjoint_inner_left, hread, hreadAdj, x.adjoint_inner_left]
    congr 1
    exact congrArg (fun T : K →L[ℂ] K => T ω) (hcomm u b).eq
  exact hd.induction hmem hclosed v

/-- Extension of the identity acts as the identity everywhere. -/
theorem extension_one (eval : W →ₗ[ℂ] H) (hd : DenseRange eval)
    (X : H →L[ℂ] H) (h : ∀ w, X (eval w) = eval w) : X = 1 := by
  apply ext_cyclic eval hd
  exact h

end DotD12Extension
#print axioms DotD12Extension.ext_cyclic
#print axioms DotD12Extension.extension_mul
#print axioms DotD12Extension.extension_adjoint
#print axioms DotD12Extension.extension_one
