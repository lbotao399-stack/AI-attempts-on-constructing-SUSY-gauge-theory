import MagneticVacuum.Division

/-! A signal on one common rectangular refinement. No positivity of the inserted word is assumed. -/

noncomputable section

open Filter Topology Function GoT LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.Xi
namespace MagneticVacuum
variable {P : Programme}

/-- No further common choice of the two axes kills every separated pair.
The interior cutoff threshold is allowed to depend on the period and the tests. -/
def Detect (X : Auxiliary P) (p c : ℕ → ℕ) : Prop :=
  ∀ q e : ℕ → ℕ, StrictMono q → StrictMono e →
    ¬ ∀ f g : Test, SepP X.d [f, g] →
      Tiny fun i N => X.pair (p (q i)) (c (e N)) f g

def Signal (X : Auxiliary P) : Prop :=
  ∃ p c : ℕ → ℕ, StrictMono p ∧ StrictMono c ∧ Detect X p c

theorem detect_sub {X : Auxiliary P} {p c : ℕ → ℕ} (h : Detect X p c)
    {r s : ℕ → ℕ} (hr : StrictMono r) (hs : StrictMono s) :
    Detect X (p ∘ r) (c ∘ s) :=
  fun q e hq he => h (r ∘ q) (s ∘ e) (hr.comp hq) (hs.comp he)

theorem detect_single {X : Auxiliary P} {p c : ℕ → ℕ} {b : ℝ}
    {f g : Test} (sep : SepP X.d [f, g]) (hb : 0 < b)
    (h : ∀ᶠ i in atTop, ∀ᶠ N in atTop, b ≤ ‖X.pair (p i) (c N) f g‖) :
    Detect X p c := by
  intro q e hq he small
  obtain ⟨i, low, high⟩ := ((small f g sep b hb).and (hq.tendsto_atTop.eventually h)).exists
  obtain ⟨N, hn, hn'⟩ := (low.and (he.tendsto_atTop.eventually high)).exists
  exact (not_le.mpr hn) hn'

/-- A direct test on the original two profiles. The estimate is prior to division. -/
theorem signal_of_absolute {X : Auxiliary P} {p c : ℕ → ℕ} (hp : StrictMono p) (hc : StrictMono c)
    {b : ℝ} (hb : 0 < b) (h : ∀ᶠ i in atTop, ∀ᶠ N in atTop,
    b * (Magnetic.vacuum (X.size (c N)) (P.tr.β (p i) (c N)) 0).re ≤ ‖pairInt X (p i) (c N)‖) :
    Signal X :=
  ⟨p, c, hp, hc, detect_single X.sep hb
    (h.mono fun _ hi => hi.mono fun _ hn => (absolute_iff X _ _ _).mp hn)⟩

theorem signal_of_twisted {X : Auxiliary P} (h : TwistedPair X) : Signal X := by
  obtain ⟨b, hb, high⟩ := pairLower_of_leaves h
  exact ⟨id, id, strictMono_id, strictMono_id, detect_single X.sep hb
    (high.mono fun _ hi => hi.mono fun _ hn => hn.trans (Complex.re_le_norm _))⟩

end MagneticVacuum

#print axioms MagneticVacuum.detect_sub
#print axioms MagneticVacuum.detect_single
#print axioms MagneticVacuum.signal_of_absolute
#print axioms MagneticVacuum.signal_of_twisted
