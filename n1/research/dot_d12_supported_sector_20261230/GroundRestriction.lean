import BoxFourier
import CompressedAverage

open Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace DotD12Ground

variable {K H V I : Type*}
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [AddCommGroup V] [Module ℂ V]

/-- The word on the common energy domain restricts to a bounded map on
the invariant ground space, using the original energy estimate and the
exact ground energy-norm read. -/
noncomputable def restrictWord
    (A : V →ₗ[ℂ] H) (i : K →ₗ[ℂ] V) (energy : V → H) (C : ℝ)
    (hA : ∀ v, ‖A v‖ ≤ C * ‖energy v‖)
    (hground : ∀ v, ‖energy (i v)‖ = ‖v‖) : K →L[ℂ] H :=
  (A.comp i).mkContinuous C (fun v => by
    change ‖A (i v)‖ ≤ C * ‖v‖
    rw [← hground v]
    exact hA (i v))

theorem restrictWord_read
    (A : V →ₗ[ℂ] H) (i : K →ₗ[ℂ] V) (energy : V → H) (C : ℝ)
    (hA : ∀ v, ‖A v‖ ≤ C * ‖energy v‖)
    (hground : ∀ v, ‖energy (i v)‖ = ‖v‖) (v : K) :
    restrictWord A i energy C hA hground v = A (i v) := rfl

theorem restrictWord_bound
    (A : V →ₗ[ℂ] H) (i : K →ₗ[ℂ] V) (energy : V → H) (C : ℝ)
    (hC : 0 ≤ C)
    (hA : ∀ v, ‖A v‖ ≤ C * ‖energy v‖)
    (hground : ∀ v, ‖energy (i v)‖ = ‖v‖) :
    ‖restrictWord A i energy C hA hground‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro v
  rw [restrictWord_read, ← hground v]
  exact hA (i v)

/-- For each original Hilbert vector its own finite joint spectral
measure gives the very same strong ground-projection limit. -/
theorem strong_ground_average
    (J : K →L[ℂ] H) (M : ℕ → H →L[ℂ] H)
    (ν : H → Measure (Fin 4 → ℝ)) (hν : ∀ v, IsFiniteMeasure (ν v))
    (hspectral : ∀ v n, ‖M n v - J (J.adjoint v)‖ ^ 2 =
      ∫ p, ‖DotD12Box.coefficient n p -
        ({0} : Set (Fin 4 → ℝ)).indicator (fun _ => (1 : ℂ)) p‖ ^ 2 ∂ν v) :
    ∀ v, Tendsto (fun n => M n v) atTop (𝓝 (J (J.adjoint v))) := by
  intro v
  letI : IsFiniteMeasure (ν v) := hν v
  exact DotD12Spectral.strong_from_spectral_read (ν v) DotD12Box.coefficient
    DotD12Box.coefficient_measurable DotD12Box.coefficient_zero
    (fun n p => (DotD12Box.coefficient_norm n p).le)
    (fun n => M n v) (J (J.adjoint v)) (hspectral v)

/-- Sectors (9) and odd vanishing from the actual normalized rectangular
Fourier coefficient and original vector-specific spectral identity,
rather than an independently hypothesized strong convergence. -/
theorem compressed_words_from_spectral_boxes
    (J : K →L[ℂ] H) (D : I → K →L[ℂ] H)
    (odd : I → Bool) (dual : I → I) (M : ℕ → H →L[ℂ] H)
    (ν : H → Measure (Fin 4 → ℝ)) (hν : ∀ v, IsFiniteMeasure (ν v))
    (hspectral : ∀ v n, ‖M n v - J (J.adjoint v)‖ ^ 2 =
      ∫ p, ‖DotD12Box.coefficient n p -
        ({0} : Set (Fin 4 → ℝ)).indicator (fun _ => (1 : ℂ)) p‖ ^ 2 ∂ν v)
    (hdual : ∀ a, DotD12AverageCompression.compress J D (dual a) =
      (DotD12AverageCompression.compress J D a).adjoint)
    (hodd : ∀ a, odd (dual a) = odd a)
    (hlocal : ∀ a b u v, ∀ᶠ n in atTop,
      ⟪D (dual a) u, M n (D b v)⟫_ℂ =
        DotD12AverageCompression.paritySign (odd a) (odd b) *
          ⟪M n (D (dual b) u), D a v⟫_ℂ) :
    (∀ a, odd a = true → DotD12AverageCompression.compress J D a = 0) ∧
      (∀ a b, Commute (DotD12AverageCompression.compress J D a)
        (DotD12AverageCompression.compress J D b)) :=
  DotD12AverageCompression.compressed_commutativity_from_averages
    J D odd dual M (strong_ground_average J M ν hν hspectral) hdual hodd hlocal

end DotD12Ground
#print axioms DotD12Ground.restrictWord_read
#print axioms DotD12Ground.restrictWord_bound
#print axioms DotD12Ground.strong_ground_average
#print axioms DotD12Ground.compressed_words_from_spectral_boxes

namespace DotD12Ground
variable {K H I : Type*}
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The compressed adjoint is not an independent input: the original
word adjoint pairing on two ground vectors supplies it. -/
theorem compressed_adjoint_from_word_pairing
    (J : K →L[ℂ] H) (D : I → K →L[ℂ] H) (dual : I → I)
    (hpair : ∀ a u v, ⟪J u, D a v⟫_ℂ = ⟪D (dual a) u, J v⟫_ℂ) :
    ∀ a, DotD12AverageCompression.compress J D (dual a) =
      (DotD12AverageCompression.compress J D a).adjoint := by
  intro a
  ext u
  apply ext_inner_right ℂ
  intro v
  rw [(DotD12AverageCompression.compress J D a).adjoint_inner_left]
  change ⟪J.adjoint (D (dual a) u), v⟫_ℂ =
    ⟪u, J.adjoint (D a v)⟫_ℂ
  rw [J.adjoint_inner_left, J.adjoint_inner_right]
  exact (hpair a u v).symm

end DotD12Ground
#print axioms DotD12Ground.compressed_adjoint_from_word_pairing

namespace DotD12Ground
variable {K H V I : Type*}
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [AddCommGroup V] [Module ℂ V]

/-- The assembled ground-compression step starts with the original word
maps on the common energy domain, not separate supplied bounded maps,
their adjoints, or a separately supplied strong convergence. -/
theorem ground_commutative_from_word_domain
    (J : K →L[ℂ] H) (i : K →ₗ[ℂ] V) (A : I → V →ₗ[ℂ] H)
    (energy : I → V → H) (C : I → ℝ)
    (hA : ∀ a v, ‖A a v‖ ≤ C a * ‖energy a v‖)
    (hg : ∀ a u, ‖energy a (i u)‖ = ‖u‖)
    (odd : I → Bool) (dual : I → I) (M : ℕ → H →L[ℂ] H)
    (ν : H → Measure (Fin 4 → ℝ)) (hν : ∀ v, IsFiniteMeasure (ν v))
    (hspectral : ∀ v n, ‖M n v - J (J.adjoint v)‖ ^ 2 =
      ∫ p, ‖DotD12Box.coefficient n p -
        ({0} : Set (Fin 4 → ℝ)).indicator (fun _ => (1 : ℂ)) p‖ ^ 2 ∂ν v)
    (hpair : ∀ a u v, ⟪J u, A a (i v)⟫_ℂ = ⟪A (dual a) (i u), J v⟫_ℂ)
    (hodd : ∀ a, odd (dual a) = odd a)
    (hlocal : ∀ a b u v, ∀ᶠ n in atTop,
      ⟪A (dual a) (i u), M n (A b (i v))⟫_ℂ =
        DotD12AverageCompression.paritySign (odd a) (odd b) *
          ⟪M n (A (dual b) (i u)), A a (i v)⟫_ℂ) :
    let D := fun a => restrictWord (A a) i (energy a) (C a) (hA a) (hg a)
    (∀ a, odd a = true → DotD12AverageCompression.compress J D a = 0) ∧
      (∀ a b, Commute (DotD12AverageCompression.compress J D a)
        (DotD12AverageCompression.compress J D b)) := by
  let D := fun a => restrictWord (A a) i (energy a) (C a) (hA a) (hg a)
  exact compressed_words_from_spectral_boxes J D odd dual M ν hν hspectral
    (compressed_adjoint_from_word_pairing J D dual hpair) hodd hlocal

end DotD12Ground
#print axioms DotD12Ground.ground_commutative_from_word_domain
