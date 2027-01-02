import ExactContacts.JetLimit

/-! # The two matrices on one fixed level of the physical filtration -/

noncomputable section
open Filter Module GoT LatticeGap LatticeGap.Xi LatticeDag LatticeDag.Xi
namespace ExactContacts.Jet

variable {P : Programme} (X : Auxiliary P) (s : Selection P.R) (q e : ℕ → ℕ)

def largeRow (n : ℕ) (w : Context SepA) (i N : ℕ) : Dual ℂ (Label.dim n) :=
  large (Ordered.atZero X.R0) (s.p (q i)) (s.c (e N)) w.left w.right w.test ∘ₗ
    (Label.dim n).subtype

def smallRow (n : ℕ) (w : Context (SepP X.d)) (i N : ℕ) : Dual ℂ (Label.dim n) :=
  small X (s.p (q i)) (s.c (e N)) w.left w.right w.test ∘ₗ (Label.dim n).subtype

theorem large_limit (a : StrictMono q) (b : StrictMono e)
    (h : Converges X s q e) (z : MassZero X) (n : ℕ) :
    ∃ A, Reads (largeRow X s q e n) A := by
  refine read_limit fun w x => ?_
  let W := w.left ++ (x.val,w.test) :: w.right
  obtain ⟨c,t⟩ := h.wordsA W (w.fits _)
  have m := (z s W (w.fits _)).sub a b
  refine ⟨c,(m.add (tiny_of_iterLim t)).congr fun i N => ?_⟩
  rw [sub_add_sub_cancel]
  rfl

theorem small_limit (h : Converges X s q e) (n : ℕ) :
    ∃ B, Reads (smallRow X s q e n) B := by
  refine read_limit fun w x => ?_
  obtain ⟨c,t⟩ := h.words _ (w.fits x.val)
  exact ⟨c,tiny_of_iterLim t⟩

def Matrices : Prop :=
  ∀ n, ∃ A B, Reads (largeRow X s q e n) A ∧ Reads (smallRow X s q e n) B ∧
    ∃ m ≤ finrank ℂ (Label.dim n), ∃ k ≤ finrank ℂ (Label.dim n),
      ∃ u : Fin m → Context SepA, ∃ v : Fin k → Context (SepP X.d),
        BasisRows A u ∧ BasisRows B v ∧ MatrixTest A B u v

end ExactContacts.Jet
