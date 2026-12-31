import ChargeLimit.Representation
import ChargeLimit.FullRead
import ChargeLimit.SmoothWords

/-! The concrete field theory associated to scalar data. The only
Hilbert space input is a dense realization of a positive matrix, which
always exists by Positive.space. -/
noncomputable section
open Paper Filter
open scoped InnerProductSpace
namespace ChargeLimit.GNS.Space
open Physical Ordered
variable {m : Word → ℂ} (R : Space (entry m)) (h : Invariant (entry m)) (D : Data)

def theory : QuantumTheory where
  H := R.H
  vacuum := R.Ω
  domain := R.domain
  field := R.field
  poincare := R.U h
  continued := D.extension

lemma vacuum_mem : (R.theory h D).vacuum ∈ (R.theory h D).domain := R.Ω.property

theorem kinematics (p : FieldNumbers m) : Kinematics (R.theory h D) where
  vacuum_mem := R.vacuum_mem h D
  linear l z f g ψ := DFunLike.congr_fun (R.linear p l z f g) ψ
  adjoint l f g ψ χ := R.adjoint l f g ψ χ
  poincare_one := R.U_one h
  poincare_mul := R.U_mul h
  poincare_domain := R.U_domain h
  vacuum_invariant := R.U_vacuum h
  covariant := R.U_covariant h
  local_ l r _ _ hs ψ := DFunLike.congr_fun (R.local_ p l r hs) ψ

lemma words (V : Kinematics (R.theory h D)) (w : Word) :
    (vec V w : (R.theory h D).H) = R.embed (ket w) := by
  rw [vec,product_word]
  exact congrArg R.domain.subtype (R.product_eq w)

lemma finite_span (V : Kinematics (R.theory h D)) : ∀ u, u ∈ polynomials V := by
  intro u
  obtain ⟨v,rfl⟩ := R.onto u
  induction v using atom_induction with
  | hz => rw [map_zero]; exact (polynomials V).zero_mem
  | ha u v hu hv => rw [map_add]; exact (polynomials V).add_mem hu hv
  | hs z w =>
    rw [map_smul]
    apply (polynomials V).smul_mem
    exact Submodule.subset_span ⟨w,Subtype.ext (R.words h D V w)⟩

lemma cyclic_ (V : Kinematics (R.theory h D)) :
    Dense (Submodule.span ℂ {ψ : (R.theory h D).H | ∃ w, ψ = (R.theory h D).word w (vacuum V)} : Set (R.theory h D).H) := by
  apply R.cyclic.mono
  apply Submodule.span_mono
  rintro _ ⟨w,rfl⟩
  exact ⟨w,rfl⟩

theorem prior (p : FieldNumbers m) : SectorBase (R.theory h D) :=
  sector_of_dense_words (R.kinematics h D p) (R.tempered p) R.total
    (R.finite_span h D _) (R.cyclic_ h D _)

theorem canonical (p : FieldNumbers m) : WordCore (R.prior h D p) :=
  R.finite_span h D _

lemma moment (V : Kinematics (R.theory h D)) (w : Word) : vacuumNumber V w = m w := by
  rw [vacuumNumber,vec,product_word]
  exact R.vacuum_expectation w

lemma agrees (r : Ordered.Regular D) (k : ℕ) : Agrees D (sector (R.theory h D)) k :=
  fun l f hf => (r.provides l).2 f hf

end ChargeLimit.GNS.Space
