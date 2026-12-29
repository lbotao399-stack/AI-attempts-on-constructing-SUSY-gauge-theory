import RadiusSecond
import LocalCurrent
import LocalProfiles

/-!
# Fixed test families and the alphabet below a winning radius
-/
noncomputable section
open Filter GoT
open scoped Filter
namespace LocalCharge
variable {I : Type} {T : Theory} {f : Filter I} {p : ℝ} {R : ℕ → ℝ}

variable {g : ℕ → Test} {n : I → ℕ} {B r : I → ℝ} {S : Set (I → Test)}

def fixed (I : Type) : Set (I → Test) :=
  {u | ∃ h : Test, HasCompactSupport h ∧ u = fun _ => h}

def pool (f : Filter I) (R : ℕ → ℝ) (g : ℕ → Test) (n : I → ℕ) : Set (I → Test) :=
  fixed I ∪ {u | ∃ m : I → ℕ, (∀ᶠ i in f, R (m i) ≤ previous R (n i)) ∧ u = g ∘ m}

theorem widen {A : Family I T.U.smooth} {S' : Set (I → Test)}
    (sub : S ⊆ S') (a : Poly (alphabet T S) A) :
    Poly (alphabet T S') A := by
  induction a with
  | gen h =>
    obtain ⟨V, u, hu, rfl⟩ := h
    exact alphabet_gen V (sub hu)
  | unit => exact .unit
  | plus _ _ a b => exact .plus a b
  | mul _ _ a b => exact .mul a b
  | scalar c _ a => exact .scalar c a

theorem fixed_growth (h : Rules T) :
    ∀ A ∈ alphabet T (fixed I), (graph T).Moderate f B A := by
  rintro _ ⟨V, _, ⟨u, _, rfl⟩, rfl⟩
  exact fixed_bound h V u

theorem pool_growth (h : Inputs T p R g) :
    ∀ A ∈ alphabet T (pool f R g n),
      (graph T).Moderate f (fun i => scale p (previous R (n i))) A := by
  rintro _ ⟨V, u, (hu|⟨m,lt,rfl⟩),rfl⟩
  · exact fixed_growth h.rules _ ⟨V,u,hu,rfl⟩
  · exact (h.profiles V).moderate h.schedule lt

#print axioms LocalCharge.fixed
#print axioms LocalCharge.pool
#print axioms LocalCharge.widen
#print axioms LocalCharge.fixed_growth
#print axioms LocalCharge.pool_growth
end LocalCharge
