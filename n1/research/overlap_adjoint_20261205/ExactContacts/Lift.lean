import ExactContacts.Window

/-! # Compact Schwartz representatives of smooth unit-period tests -/

noncomputable section
open GoT LatticeGap.Xi
open scoped ContDiff ComplexOrder
namespace ExactContacts.Marked

variable {d : ℝ} {f g : (Fin 4 → ℝ) → ℝ}

def lifted (d : ℝ) (f : (Fin 4 → ℝ) → ℝ) (x : E4) : ℂ :=
  (sheet d x * f (chart d x) : ℝ)

theorem lift_smooth (d : ℝ) (s : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (lifted d f) :=
  Complex.ofRealCLM.contDiff.comp ((sheet_smooth d).mul (s.comp (chart_smooth d)))

theorem lift_sheet (d : ℝ) (f : (Fin 4 → ℝ) → ℝ) :
    tsupport (lifted d f) ⊆ tsupport (sheet d) :=
  closure_mono (fun x h z => h (by simp [lifted,z]))

theorem lift_chart (d : ℝ) (f : (Fin 4 → ℝ) → ℝ) :
    tsupport (lifted d f) ⊆ chart d ⁻¹' tsupport f :=
  closure_minimal (fun _ h => subset_tsupport f (fun z => h (by simp [lifted,z])))
    ((isClosed_tsupport _).preimage (chart_smooth _).continuous)

theorem lift_compact (p : 0 < d) (f : (Fin 4 → ℝ) → ℝ) :
    HasCompactSupport (lifted d f) :=
  (sheet_compact p).isCompact.of_isClosed_subset (isClosed_tsupport _) (lift_sheet d f)

def compactTest (p : 0 < d) (s : ContDiff ℝ ∞ f) : Test :=
  (lift_compact p f).toSchwartzMap (lift_smooth d s)

theorem lift_box (p : 0 < d) (s : ContDiff ℝ ∞ f) :
    HasCompactSupport (compactTest p s) ∧ tsupport (compactTest p s) ⊆ cube d := by
  refine ⟨lift_compact p f,fun x a i => ?_⟩
  exact ((sheet_support p (lift_sheet d f a)) i).trans_lt (by linarith)

theorem lift_pos (p : 0 < d) (s : ContDiff ℝ ∞ f) (a : ∀ x, 0 ≤ f x) (x : E4) :
    0 ≤ compactTest p s x :=
  Complex.nonneg_iff.mpr ⟨mul_nonneg (Finset.prod_nonneg fun _ _ => share_pos _) (a _),rfl⟩

theorem lift_separated (p : 0 < d) (s : ContDiff ℝ ∞ f) (t : ContDiff ℝ ∞ g)
    (a : ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, ∀ k : Fin 4 → ℤ, (fun i => (k i:ℝ)) ≠ x-y) :
    SepP d [compactTest p s,compactTest p t] := by
  refine ⟨?_,List.pairwise_cons.mpr ⟨?_,by simp⟩⟩
  · intro z h
    rw [List.mem_cons,List.mem_singleton] at h
    rcases h with rfl|rfl
    · exact lift_box p s
    exact lift_box p t
  intro z h
  rw [List.mem_singleton] at h
  subst z
  intro x hx y hy k
  by_contra! e
  apply a _ (lift_chart d f hx) _ (lift_chart d g hy) (fun i => k (i+1))
  funext i
  simp only [Pi.sub_apply,chart,e (i+1),← sub_div,add_sub_cancel_left]
  field_simp

theorem lift_profiles (p : 0 < d) (s : ContDiff ℝ ∞ f) (t : ContDiff ℝ ∞ g)
    (a : ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, ∀ k : Fin 4 → ℤ, (fun i => (k i:ℝ)) ≠ x-y)
    (u : ∀ x, 0 ≤ f x) (v : ∀ y, 0 ≤ g y) :
    Profiles d (compactTest p s) (compactTest p t) :=
  ⟨lift_separated p s t a,lift_pos p s u,lift_pos p t v⟩

end ExactContacts.Marked
