import ConeCovariance
import CyclicMASA

open Set
open scoped InnerProductSpace
namespace DotD12GroundCenter
variable {H K W X : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Restriction of the actual original bounded operator to the
translation-invariant ground space, using the original inclusion. -/
noncomputable def restrict (J : K →L[ℂ] H) (T : H →L[ℂ] H) : K →L[ℂ] K :=
  J.adjoint.comp (T.comp J)

/-- An original T commuting with all translations preserves the
ground range, so the compression is its genuine restriction. -/
theorem restrict_from_fixed (J : K →L[ℂ] H) (U : X → H →L[ℂ] H)
    (T : H →L[ℂ] H) (hJ : ∀ v, J.adjoint (J v) = v)
    (hfixed : ∀ v : H, (∀ x, U x v = v) ↔ v ∈ Set.range J)
    (hc : ∀ x, Commute T (U x)) :
    ∀ v, T (J v) = J (restrict J T v) := by
  intro v
  have hv := (hfixed (J v)).mpr ⟨v,rfl⟩
  have ht : ∀ x, U x (T (J v)) = T (J v) := by
    intro x
    have hh := congrArg (fun F : H →L[ℂ] H => F (J v)) (hc x).eq
    change T (U x (J v)) = U x (T (J v)) at hh
    rw [hv x] at hh
    exact hh.symm
  obtain ⟨w,hw⟩ := (hfixed (T (J v))).mp ht
  change T (J v) = J (J.adjoint (T (J v)))
  rw [← hw,hJ]

/-- Restriction and adjoint coincide as operators on the very same
ground space, not a newly chosen Hilbert representation. -/
theorem restrict_adjoint (J : K →L[ℂ] H) (T : H →L[ℂ] H) :
    (restrict J T).adjoint = restrict J T.adjoint := by
  ext v
  apply ext_inner_left ℂ
  intro w
  rw [(restrict J T).adjoint_inner_right]
  change ⟪J.adjoint (T (J w)),v⟫_ℂ = ⟪w,J.adjoint (T.adjoint (J v))⟫_ℂ
  rw [J.adjoint_inner_left,J.adjoint_inner_right,T.adjoint_inner_right]

/-- If T and T† preserve the ground range, then J† intertwines T
with its ground restriction. This is the reducing-space step. -/
theorem ground_read (J : K →L[ℂ] H) (T : H →L[ℂ] H)
    (ha : ∀ v, T.adjoint (J v) = J (restrict J T.adjoint v)) :
    ∀ w, J.adjoint (T w) = restrict J T (J.adjoint w) := by
  intro w
  apply ext_inner_left ℂ
  intro v
  rw [J.adjoint_inner_right,← T.adjoint_inner_left,ha,
      ← J.adjoint_inner_right,← restrict_adjoint, (restrict J T).adjoint_inner_left]

/-- This gives commutation with the original ground projection,
including the off-diagonal zero conditions. -/
theorem ground_projection_commutes (J : K →L[ℂ] H) (T : H →L[ℂ] H)
    (ht : ∀ v, T (J v) = J (restrict J T v))
    (ha : ∀ v, T.adjoint (J v) = J (restrict J T.adjoint v)) :
    Commute T (J.comp J.adjoint) := by
  ext w
  change T (J (J.adjoint w)) = J (J.adjoint (T w))
  rw [ht,ground_read J T ha]

/-- A ground compression of each original polynomial word commutes
with the ground restriction of T, from its actual word-domain read. -/
theorem compressed_commutes (J : K →L[ℂ] H) (T : H →L[ℂ] H)
    (A : W → K → H) (B : W → K →L[ℂ] K)
    (ha : ∀ v, T.adjoint (J v) = J (restrict J T.adjoint v))
    (hB : ∀ a v, B a v = J.adjoint (A a v))
    (hc : ∀ a v, T (A a v) = A a (restrict J T v)) :
    ∀ a, Commute (B a) (restrict J T) := by
  intro a
  ext v
  change B a (restrict J T v) = restrict J T (B a v)
  rw [hB,hB,← ground_read J T ha, hc]

/-- Commutation with the original compressed words and their
actual duals yields membership in the full generated commutant. -/
theorem generated_commutant (B : W → K →L[ℂ] K) (dual : W → W)
    (t : K →L[ℂ] K) (hdual : ∀ a, B (dual a) = (B a).adjoint)
    (hc : ∀ a, Commute (B a) t) :
    t ∈ Set.centralizer ((StarAlgebra.adjoin ℂ (Set.range B)) : Set (K →L[ℂ] K)) := by
  have ht : t ∈ StarSubalgebra.centralizer ℂ (Set.range B) := by
    apply (StarSubalgebra.mem_centralizer_iff ℂ).mpr
    rintro _ ⟨a,rfl⟩
    refine ⟨(hc a).eq,?_⟩
    change (B a).adjoint * t = t * (B a).adjoint
    rw [← hdual]
    exact (hc (dual a)).eq
  intro x hx
  have hh := StarAlgebra.adjoin_le_centralizer_centralizer ℂ (Set.range B) hx
  exact ((StarSubalgebra.mem_centralizer_iff ℂ).mp hh t ht).1 |>.symm

/-- The argument in Sectors 2(c) identifies T with the original
extension of its ground restriction, via the dense cyclic read (2).
The actual central extension operator is a supplied result of 2(b). -/
theorem original_extension_identity [AddCommGroup W] [Module ℂ W]
    (eval : W →ₗ[ℂ] H) (hd : DenseRange eval)
    (J : K →L[ℂ] H) (ω : K) (T Z : H →L[ℂ] H)
    (A : W → K → H)
    (hT : ∀ a, T (eval a) = A a (restrict J T ω))
    (hZ : ∀ a, Z (eval a) = A a (restrict J T ω)) :
    T = Z :=
  DotD12Extension.ext_cyclic eval hd T Z (fun a => (hT a).trans (hZ a).symm)

end DotD12GroundCenter
#print axioms DotD12GroundCenter.restrict_from_fixed
#print axioms DotD12GroundCenter.restrict_adjoint
#print axioms DotD12GroundCenter.ground_read
#print axioms DotD12GroundCenter.ground_projection_commutes
#print axioms DotD12GroundCenter.compressed_commutes
#print axioms DotD12GroundCenter.generated_commutant
#print axioms DotD12GroundCenter.original_extension_identity

namespace DotD12GroundCenter
variable {H K W X : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [AddCommGroup W] [Module ℂ W]

/-- Assembly of Sectors 2(c): a weak commutant operator gives a
member of the ground bicommutant and equals its original central
extension, using the actual ground and cyclic representations. -/
theorem weak_commutant_identified
    (eval : W →ₗ[ℂ] H) (hdense : DenseRange eval)
    (mul : W → W → W) (dual : W → W) (one : W)
    (J : K →L[ℂ] H) (ω : K) (U : X → H →L[ℂ] H)
    (T Z : H →L[ℂ] H) (A : W → K → H) (B : W → K →L[ℂ] K)
    (hJ : ∀ v, J.adjoint (J v) = v)
    (hfixed : ∀ v : H, (∀ x, U x v = v) ↔ v ∈ Set.range J)
    (hcomm : ∀ x, Commute T (U x)) (hcommAdj : ∀ x, Commute T.adjoint (U x))
    (hω : eval one = J ω) (hmul : ∀ a, eval (mul a one) = eval a)
    (hweak : DotD12Weak.WeakCommutes eval mul dual T)
    (hpair : ∀ a c, ⟪eval (mul (dual a) c),J (restrict J T ω)⟫_ℂ =
      ⟪eval c,A a (restrict J T ω)⟫_ℂ)
    (hB : ∀ a v, B a v = J.adjoint (A a v))
    (hBω : ∀ a, B a ω = J.adjoint (eval a))
    (hdual : ∀ a, B (dual a) = (B a).adjoint)
    (hBc : ∀ a b, Commute (B a) (B b))
    (hdomain : ∀ a v, T (A a v) = A a (restrict J T v))
    (hZ : ∀ a, Z (eval a) = A a (restrict J T ω)) :
    let C := (StarAlgebra.adjoin ℂ (Set.range B) : Set (K →L[ℂ] K))
    restrict J T ∈ Set.centralizer (Set.centralizer C) ∧ T = Z := by
  have ht := restrict_from_fixed J U T hJ hfixed hcomm
  have ha := restrict_from_fixed J U T.adjoint hJ hfixed hcommAdj
  have hc := generated_commutant B dual (restrict J T) hdual
    (compressed_commutes J T A B ha hB hdomain)
  have hmasa := DotD12MASA.actual_masa_from_projected_words J eval B dual ω hJ
    hdense hBω hdual hBc
  constructor
  · change restrict J T ∈ Set.centralizer (Set.centralizer (StarAlgebra.adjoin ℂ (Set.range B) : Set (K →L[ℂ] K)))
    rw [← hmasa]
    exact hc
  · apply original_extension_identity eval hdense J ω T Z A _ hZ
    have hη : T (eval one) = J (restrict J T ω) := by rw [hω,ht]
    exact DotD12Weak.weak_word_read eval mul dual one _ _ T hdense hmul hη hpair hweak

end DotD12GroundCenter
#print axioms DotD12GroundCenter.weak_commutant_identified
