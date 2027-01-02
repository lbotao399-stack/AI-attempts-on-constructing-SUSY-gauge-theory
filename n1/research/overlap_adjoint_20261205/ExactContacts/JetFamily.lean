import ExactContacts.JetProduct

/-!
# A full assignment from independent physical columns

A subtracted interaction can choose any admissible tables on the
new columns. The derivative extension agrees on those columns
after smearing, before integration, for every link configuration.
-/

noncomputable section
open GoT LatticeGap LatticeDag LatticeDag.OneMap
open LatticeCharacter Recon.Quarter OrderedIndex TotalJets TensorJets
namespace ExactContacts.Jet

variable {tr : Trajectory} (J : ℕ → Renormalization tr) (b : Seeds J)

def family : Renormalization tr := averaged (completion J b)

theorem family_reg : Regular (family J b) := regular_extension J b

theorem family_cov : Covariant (family J b) := averaged_covariant (extension J b).2.1

theorem family_plane (h : ∀ n, QuarterCovariant (J n)) : QuarterCovariant (family J b) :=
  averaged_quarter (completion_plane J b h)

theorem family_phase (h : ∀ n, Aligned (J n)) : Aligned (family J b) :=
  averaged_aligned (completion_aligned J b h)

theorem family_independent {n : ℕ} {V : Label} (v : V ∈ fresh n (old n)) (i N : ℕ) :
    (packed (family J b)).ren i N V = (packed (J (n+1))).ren i N V := by
  rw [family,sorted_row]
  exact congrFun (congrFun (at_origin J b v) i) N

theorem family_smear {n : ℕ} {V : Label} (v : V ∈ fresh n (old n))
    (i N : ℕ) (f : Test) :
    (family J b).smear i N V f = (J (n+1)).smear i N V f := by
  rw [← packed_smear (family J b),← packed_smear (J (n+1))]
  funext U
  simp only [Renormalization.smear,family_independent J b v]

theorem family_six {V : Label} (v : V ∈ Label.dim 6) (i N : ℕ) {P : Raw}
    (h : (J 5).ren i N V = Finsupp.single [] P) :
    (family J b).ren i N V = Finsupp.single [] P := by
  have e : V ∈ fresh 4 (old 4) := ⟨v,LinearMap.mem_ker.mpr (old_four V)⟩
  refine averaged_initial _ _ _ _ _ ?_
  have g : (completion J b).ren i N V = (packed (J 5)).ren i N V :=
    congrFun (congrFun (at_origin J b e) i) N
  exact g.trans (packed_initial _ _ _ _ _ h)

theorem family_faithful (u : ∀ i N, Function.Injective ((completion J b).ren i N))
    (i N : ℕ) : Function.Injective ((family J b).ren i N) := by
  intro V W e
  apply u i N
  have a : (packed (family J b)).ren i N V = (packed (family J b)).ren i N W :=
    congrArg collect e
  rw [family,sorted_row] at a
  exact a

end ExactContacts.Jet
