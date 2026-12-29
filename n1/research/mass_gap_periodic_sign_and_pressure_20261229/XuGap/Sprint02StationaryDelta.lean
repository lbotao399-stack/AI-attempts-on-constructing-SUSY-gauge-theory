import XuGap.Sprint02FullChild
import Mathlib.Tactic.NormNum

/-!
Leading constant-curl part of the two-mark read. The rooted stationary
potential may be in a different linearized tree gauge at every occurrence.
Only its curl is used. There is no fine-translation law on that potential.
-/

noncomputable section
namespace XuGap.Sprint02

variable {F : Type} [AddCommGroup F]

def curl (A : Site → Site → F) (x a b : Site) : F :=
  A x a + A (x + a) b - A (x + b) a - A x b

def gauged (A : Site →+ (Site → F)) (c : Site → F) (ψ : Site → F)
    (x a : Site) : F := A x a + c a + (ψ (x + a) - ψ x)

theorem curl_gauged (A : Site →+ (Site → F)) (c ψ : Site → F) (x a b : Site) :
    curl (gauged A c ψ) x a b = A a b - A b a := by
  simp only [curl, gauged, map_add, Pi.add_apply, add_right_comm x a b]
  abel

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Constant curvature O1 and O2 have opposite coefficients at the
two shifted sites. The coefficient map can contain both spin channels. -/
def centered (a : Site) (v : E) (r : Site) : E :=
  (if r = a then v else 0) - (if r = -a then v else 0)

omit [NormedSpace ℝ E] in
theorem centered_odd (a : Site) (v : E) (r : Site) :
    centered a v (-r) = -centered a v r := by
  simp [centered, neg_eq_iff_eq_neg]

/-- A fixed curvature component. D denotes the flat opposite-chirality
kernel including its spin prefactors. W includes the two centered
subtractions. The last term is an oriented plaquette difference, also
covering the linear force and O3 with arbitrary fixed tensor weights. -/
def stencil (D W : F → Site → E) (div : F →+ E) (a b t x r : Site)
    (A : Site → Site → F) : E :=
  D (curl A x a b) r + W (curl A x a b) r +
    div (curl A x a b - curl A (x + t) a b)

omit [NormedSpace ℝ E] in
theorem stencil_gauged (D W : F → Site → E) (div : F →+ E) (a b t x r : Site)
    (A : Site →+ (Site → F)) (c ψ : Site → F) :
    stencil D W div a b t x r (gauged A c ψ) =
      D (A a b - A b a) r + W (A a b - A b a) r := by
  simp [stencil, curl_gauged]

def discreteRow (d : Site → E) (hd : Summable (fun r => ‖d r‖)) : Row E :=
  ⟨Site, id, d, hd⟩

theorem odd_total (d : Site → E) (hd : Summable (fun r => ‖d r‖))
    (h : ∀ r, d (-r) = -d r) : (discreteRow d hd).total = 0 := by
  change (∑' r, d r) = 0
  have e : (∑' r, d r) = -(∑' r, d r) := by
    calc
      _ = ∑' r, d (-r) := ((Equiv.neg Site).tsum_eq d).symm
      _ = ∑' r, -d r := tsum_congr h
      _ = _ := tsum_neg
  have z : (2 : ℝ) • (∑' r, d r) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp e
  exact (smul_eq_zero.mp z).resolve_left (by norm_num)

variable {L : ℕ} [CompleteSpace E]

/-- Direct signed mixed read, summed once over each source child. The
representative, chart, base point and backward difference may vary with
all labels. In particular they need not agree at opposite displacements. -/
theorem stationary_first (s : Section4 L) (K : Kernel L E)
    (D W : F → Site → E) (div : F →+ E) (a b : Site)
    (A : Site →+ (Site → F))
    (c ψ : (Digit L × K.V) × Site → Site → F)
    (t x : (Digit L × K.V) × Site → Site)
    (hD : ∀ B r, D B (-r) = -D B r) (hW : ∀ B r, W B (-r) = -W B r)
    (hd : Summable (fun r => ‖D (A a b - A b a) r + W (A a b - A b a) r‖)) :
    HasSum (fun p : (Digit L × K.V) × Site =>
      K.op (p.1.1 + residue L p.2, p.1.2)
        (stencil D W div a b (t p) (x p) p.2 (gauged A (c p) (ψ p)))) 0 := by
  let d := fun r => D (A a b - A b a) r + W (A a b - A b a) r
  have hz := odd_total d hd (by intro r; simp [d, hD, hW, add_comm])
  have hs := (push s (discreteRow d hd) K).absSum.of_norm.hasSum
  rw [← Row.total, push_zero _ _ _ hz] at hs
  simp only [stencil_gauged]
  exact hs

omit [AddCommGroup F] in
/-- Independent of any symmetry of the *potential*, each new occurrence
continues with its own position and with the same constant-curl row. -/
theorem stationary_ages (layers : ℕ → Layer L E)
    (D W : F → Site → E) (B : F)
    (hD : ∀ r, D B (-r) = -D B r) (hW : ∀ r, W B (-r) = -W B r)
    (hd : Summable (fun r => ‖D B r + W B r‖)) (n : ℕ) :
    let g := discreteRow (fun r => D B r + W B r) hd
    (evolve layers g n).1.total = 0 ∧ (evolve layers g n).2.total = 0 := by
  apply all_reference_ages
  apply odd_total
  intro r
  simp [hD, hW, add_comm]

/-- A centered pair with an arbitrary child-dependent response w.
Reindexing exposes the precise defect against the landing test F. -/
theorem weighted_pair [NeZero L] (w f : Digit L → ℝ) (r : Digit L) :
    (∑ u, w u * (f (u + r) - f (u - r))) =
    ∑ a, (w (a - r) - w (a + r)) * f a := by
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · simpa using Equiv.sum_comp (Equiv.addRight r) (fun a => w (a - r) * f a)
  · simpa [sub_eq_add_neg] using
      Equiv.sum_comp (Equiv.addRight (-r)) (fun a => w (a + r) * f a)

theorem weighted_pair_iff [NeZero L] (w : Digit L → ℝ) (r : Digit L) :
    (∀ f : Digit L → ℝ, (∑ u, w u * (f (u + r) - f (u - r))) = 0) ↔
      ∀ a, w (a - r) = w (a + r) := by
  classical
  simp only [weighted_pair]
  constructor
  · intro hz a
    have h := hz (fun z => if z = a then 1 else 0)
    simpa [mul_ite, sub_eq_zero] using h
  · intro h f
    simp [h]

/-- A surviving child mask destroys cancellation whenever the two
landing sites differ. This is a finite obstruction, not a field claim. -/
theorem masked_pair [NeZero L] (r : Digit L) (hr : -r ≠ r) :
    (∑ u : Digit L, (if u = 0 then (1 : ℝ) else 0) *
      ((if u + r = r then (1 : ℝ) else 0) - (if u - r = r then 1 else 0))) = 1 := by
  simp [ite_mul, hr]

end XuGap.Sprint02

#print axioms XuGap.Sprint02.curl_gauged
#print axioms XuGap.Sprint02.centered_odd
#print axioms XuGap.Sprint02.stencil_gauged
#print axioms XuGap.Sprint02.odd_total
#print axioms XuGap.Sprint02.stationary_first
#print axioms XuGap.Sprint02.stationary_ages
#print axioms XuGap.Sprint02.weighted_pair
#print axioms XuGap.Sprint02.weighted_pair_iff
#print axioms XuGap.Sprint02.masked_pair
