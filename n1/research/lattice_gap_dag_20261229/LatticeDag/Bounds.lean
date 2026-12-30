import LatticeDag.Compact
import LatticeDag.Selection
import LatticeDag.Exchange
import LatticeGap.Root

/-!
# The two uniform bounds from estimates on the lattice

`FixedPeriodBound R` and `LimitBound R` (file `CompactDefs`) follow from six leaves, `B1` to `B4`, `B6`, `B7`.
All leaves are about the integral of `LatticeGap`; `Leaves R z D` collects them.

* The leaves `B3` to `B6` are for gluino mass exactly 0, as in the notes of the directory
  `overlap_adjoint_20261205` ("OA" below). `B7` goes to the mass of the trajectory.
* Proved here: the division by the vacuum, the chessboard estimate in the cutoff limit, the passage from the scalar
  subtraction of the notes to the mean value in `R.corr`, the scaling of the test functions, and all labels from `G`.
* No leaf assumes a bound on `R.corr`. All paper proofs are conditional on the estimates of the November manuscript.
-/

open Filter Topology GoT LatticeGap Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
noncomputable section
namespace LatticeDag.BoundsSplit

/-! ## Three general lemmas -/

/-- The chessboard estimate on one axis with the planes at `0` and `H`. -/
theorem chess_line {p : ℕ → ℝ} {H : ℕ} {K : ℝ} (hK : 1 ≤ K) (h0 : ∀ b, 0 ≤ p b) (hz : p 0 ≤ 1)
    (hf : p (2 * H) ≤ K ^ (2 * H))
    (hs : ∀ a b, a ≤ H → b ≤ H → p (a + b) ^ 2 ≤ p (2 * a) * p (2 * b)) :
    ∀ b ≤ 2 * H, p b ≤ K ^ b := by
  have hK0 : 0 < K := by linarith
  obtain ⟨b, hb, hm⟩ := Finset.exists_max_image (Finset.range (2 * H + 1)) (fun b => p b / K ^ b)
    ⟨0, by simp⟩
  set m := p b / K ^ b with hmd
  have hb' : b ≤ 2 * H := by simpa [Nat.lt_succ_iff] using hb
  have hpb : p b = m * K ^ b := by rw [hmd, div_mul_cancel₀]; positivity
  have hm0 : 0 ≤ m := div_nonneg (h0 b) (by positivity)
  have hle : ∀ c ≤ 2 * H, p c ≤ m * K ^ c := fun c hc => by
    have := hm c (by simpa [Nat.lt_succ_iff] using hc)
    rwa [div_le_iff₀ (by positivity)] at this
  have key : m ^ 2 * K ^ (2 * b) ≤ m * K ^ (2 * b) := by
    have e : m ^ 2 * K ^ (2 * b) = p b ^ 2 := by rw [hpb, mul_pow, ← pow_mul, mul_comm b 2]
    rw [e]
    rcases le_total b H with h | h
    · have h1 := hs 0 b (Nat.zero_le _) h
      rw [zero_add, mul_zero] at h1
      calc _ ≤ _ := h1
        _ ≤ 1 * p (2 * b) := mul_le_mul_of_nonneg_right hz (h0 _)
        _ ≤ _ := by rw [one_mul]; exact hle _ (by omega)
    · have h1 := hs (b - H) H (by omega) le_rfl
      rw [Nat.sub_add_cancel h] at h1
      calc _ ≤ _ := h1
        _ ≤ (m * K ^ (2 * (b - H))) * K ^ (2 * H) :=
          mul_le_mul (hle _ (by omega)) hf (h0 _) (by positivity)
        _ = _ := by rw [mul_assoc, ← pow_add]; congr 2; omega
  have h2 : m ^ 2 ≤ m := le_of_mul_le_mul_right key (by positivity)
  have h3 : m ≤ 1 := by nlinarith
  intro c hc
  calc _ ≤ _ := hle c hc
    _ ≤ 1 * K ^ c := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = _ := one_mul _

/-- The Cauchy-Schwarz inequality from positivity of a `2 × 2` matrix. -/
theorem schwarz {x u v y : ℂ} (h : ∀ a b : ℂ, 0 ≤ (star a * a * x + star a * b * u + star b * a * v + star b * b * y).re ∧
      (star a * a * x + star a * b * u + star b * a * v + star b * b * y).im = 0) :
    ‖u‖ ^ 2 ≤ ‖x‖ * ‖y‖ := by
  have h1 := h 1 0
  have h2 := h 0 1
  have h3 := (h 1 1).2
  have h4 := (h 1 Complex.I).2
  simp only [star_one, star_zero, one_mul, zero_mul, mul_zero, add_zero, zero_add, mul_one,
    Complex.add_im, RCLike.star_def, Complex.conj_I, neg_mul, Complex.neg_im, Complex.I_mul_im,
    Complex.I_mul_I, neg_neg] at h1 h2 h3 h4
  have hx : ‖x‖ = x.re := by
    have : x = (x.re : ℂ) := by apply Complex.ext <;> simp [h1.2]
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by simpa using h1.1)]; simp
  have hy : ‖y‖ = y.re := by
    have : y = (y.re : ℂ) := by apply Complex.ext <;> simp [h2.2]
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by simpa using h2.1)]; simp
  have hvr : v.re = u.re := by rw [h1.2] at h4; linarith [h2.2]
  have hvi : v.im = -u.im := by linarith [h1.2, h2.2]
  have hn : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have q : ∀ t s : ℝ, 0 ≤ t ^ 2 * x.re - 2 * t * s * ‖u‖ ^ 2 + s ^ 2 * ‖u‖ ^ 2 * y.re := by
    intro t s
    have := (h t (-(s : ℂ) * star u)).1
    simp only [RCLike.star_def, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_conj,
      Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, hvr, hvi, h1.2, h2.2] at this
    rw [hn]
    nlinarith [this]
  rw [hx, hy]
  have g0 : 0 ≤ ‖u‖ ^ 2 := by positivity
  generalize ‖u‖ ^ 2 = g at *
  rcases (h1.1).lt_or_eq with hx0 | hx0
  · by_contra hc
    push_neg at hc
    have := q g x.re
    have hg : 0 < g := lt_of_le_of_lt (mul_nonneg h1.1 h2.1) hc
    nlinarith [mul_pos hx0 hg]
  · rcases (h2.1).lt_or_eq with hy0 | hy0
    · have := q y.re 1
      nlinarith
    · have := q 1 1
      rw [← hx0, ← hy0] at this ⊢
      nlinarith

/-- Bounded sequences converge along an ultrafilter. -/
theorem ultra_lim {𝒰 : Ultrafilter ℕ} {x : ℕ → ℂ} {M : ℝ} (h : ∀ᶠ N in (𝒰 : Filter ℕ), ‖x N‖ ≤ M) :
    Tendsto x 𝒰 (𝓝 (limUnder (𝒰 : Filter ℕ) x)) := by
  have hc := (isCompact_closedBall (0 : ℂ) M).ultrafilter_le_nhds (𝒰.map x) (by
    rw [le_principal_iff]
    exact h.mono fun N hN => by simpa using hN)
  obtain ⟨l, -, hl⟩ := hc
  exact tendsto_nhds_limUnder ⟨l, hl⟩

/-! ## Words -/

/-- The reflection of one coordinate of Euclidean space. -/
def flip (μ : Fin 4) : E4 ≃ₗᵢ[ℝ] E4 :=
  LinearIsometryEquiv.piLpCongrRight 2 fun ν => if ν = μ then LinearIsometryEquiv.neg ℝ else .refl ℝ ℝ

theorem flip_apply (μ ν : Fin 4) (x : E4) : flip μ x ν = if ν = μ then -x ν else x ν := by
  simp only [flip, LinearIsometryEquiv.piLpCongrRight_apply]
  split
  · next h => subst h; simp
  · next h => simp [h]

theorem flip_flip (μ : Fin 4) (x : E4) : flip μ (flip μ x) = x := by
  ext ν; simp only [flip_apply]; split <;> simp

/-- `f(x - v)`. -/
def shiftT (v : E4) (f : Test) : Test where
  toFun x := f (x - v)
  smooth' := f.smooth'.comp (contDiff_id.sub contDiff_const)
  decay' k n := by
    obtain ⟨C, hC⟩ := f.decay' k n
    obtain ⟨C', hC'⟩ := f.decay' 0 n
    refine ⟨2 ^ (k - 1) * (C + ‖v‖ ^ k * C'), fun x => ?_⟩
    rw [iteratedFDeriv_comp_sub]
    have h1 := hC (x - v)
    have h2 := hC' (x - v)
    rw [pow_zero, one_mul] at h2
    have h3 : ‖x‖ ^ k ≤ 2 ^ (k - 1) * (‖x - v‖ ^ k + ‖v‖ ^ k) := by
      refine (pow_le_pow_left₀ (norm_nonneg _) (by simpa using norm_add_le (x - v) v) k).trans ?_
      exact add_pow_le (norm_nonneg _) (norm_nonneg _) k
    calc _ ≤ 2 ^ (k - 1) * (‖x - v‖ ^ k + ‖v‖ ^ k) * ‖iteratedFDeriv ℝ n f.toFun (x - v)‖ :=
          mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
      _ = 2 ^ (k - 1) * (‖x - v‖ ^ k * ‖iteratedFDeriv ℝ n f.toFun (x - v)‖ +
          ‖v‖ ^ k * ‖iteratedFDeriv ℝ n f.toFun (x - v)‖) := by ring
      _ ≤ _ := by gcongr

/-- `conj f(x')` with one coordinate reflected. -/
def reflT (μ : Fin 4) (f : Test) : Test where
  toFun x := star (f (flip μ x))
  smooth' := Complex.conjCLE.contDiff.comp (f.smooth'.comp (flip μ).contDiff)
  decay' k n := by
    obtain ⟨C, hC⟩ := f.decay' k n
    refine ⟨C, fun x => ?_⟩
    have h1 : iteratedFDeriv ℝ n (fun x => star (f (flip μ x))) x =
        iteratedFDeriv ℝ n (Complex.conjLIE ∘ (f.toFun ∘ flip μ)) x := rfl
    rw [h1, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left,
      LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
    simpa using hC (flip μ x)

theorem reflT_reflT (μ : Fin 4) (f : Test) : reflT μ (reflT μ f) = f := by
  ext x; show star (star (f (flip μ (flip μ x)))) = f x
  rw [flip_flip, star_star]

theorem shiftT_supp {v : E4} {f : Test} {x : E4} (h : x ∈ tsupport (shiftT v f)) : x - v ∈ tsupport f := by
  have : tsupport (shiftT v f) ⊆ (fun x => x - v) ⁻¹' tsupport f :=
    closure_minimal (fun x hx => subset_tsupport _ hx) ((isClosed_tsupport _).preimage (by fun_prop))
  exact this h

theorem reflT_supp {μ : Fin 4} {f : Test} {x : E4} (h : x ∈ tsupport (reflT μ f)) : flip μ x ∈ tsupport f := by
  have : tsupport (reflT μ f) ⊆ flip μ ⁻¹' tsupport f := by
    refine closure_minimal (fun x hx => subset_tsupport _ ?_) ((isClosed_tsupport _).preimage (flip μ).continuous)
    intro h0
    apply hx
    show star (f (flip μ x)) = 0
    rw [h0, star_zero]
  exact this h

theorem shiftT_norm (v : E4) (f : Test) (n : ℕ) :
    SchwartzMap.seminorm ℂ 0 n (shiftT v f) ≤ SchwartzMap.seminorm ℂ 0 n f := by
  refine SchwartzMap.seminorm_le_bound ℂ 0 n _ (apply_nonneg _ _) fun x => ?_
  have : iteratedFDeriv ℝ n (shiftT v f) x = iteratedFDeriv ℝ n f (x - v) := iteratedFDeriv_comp_sub n v x
  rw [this]
  simpa using SchwartzMap.le_seminorm ℂ 0 n f (x - v)

theorem reflT_norm (μ : Fin 4) (f : Test) (n : ℕ) :
    SchwartzMap.seminorm ℂ 0 n (reflT μ f) ≤ SchwartzMap.seminorm ℂ 0 n f := by
  refine SchwartzMap.seminorm_le_bound ℂ 0 n _ (apply_nonneg _ _) fun x => ?_
  have h1 : iteratedFDeriv ℝ n (reflT μ f) x = iteratedFDeriv ℝ n (Complex.conjLIE ∘ (f ∘ flip μ)) x := rfl
  rw [h1, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left, LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
  simpa using SchwartzMap.le_seminorm ℂ 0 n f (flip μ x)

/-- A label with a test function. -/
abbrev Mark := Label × Test
/-- An ordered product of smeared fields. -/
abbrev Word := List Mark

/-- The supports have distance at least `ε`. -/
def Sep (ε : ℝ) (p q : Mark) : Prop := ∀ x ∈ tsupport p.2, ∀ y ∈ tsupport q.2, ε ≤ ‖x - y‖

theorem Sep.symm {ε : ℝ} {p q : Mark} (h : Sep ε p q) : Sep ε q p := fun x hx y hy => by
  rw [norm_sub_rev]; exact h y hy x hx

def shiftM (v : E4) (p : Mark) : Mark := (p.1, shiftT v p.2)
def reflM (θ : Fin 4 → Label → Label) (μ : Fin 4) (p : Mark) : Mark := (θ μ p.1, reflT μ p.2)

/-- The reflection of a word: reflected labels and test functions, in reversed order. -/
def reflW (θ : Fin 4 → Label → Label) (μ : Fin 4) (w : Word) : Word := (w.map (reflM θ μ)).reverse

/-- Words of at most `k` fields with labels in `𝓥`, supports in `S` with mutual distance `ε`, and test functions
with derivatives through order `r` bounded by 1. -/
structure UnitWord (𝓥 : Finset Label) (k r : ℕ) (ε : ℝ) (S : Set E4) (w : Word) : Prop where
  len : w.length ≤ k
  label : ∀ p ∈ w, p.1 ∈ 𝓥
  supp : ∀ p ∈ w, tsupport p.2 ⊆ S
  norm : ∀ p ∈ w, ∀ j ≤ r, SchwartzMap.seminorm ℂ 0 j p.2 ≤ 1
  sep : w.Pairwise (Sep ε)

namespace UnitWord
variable {𝓥 : Finset Label} {k r r' : ℕ} {ε : ℝ} {S S' : Set E4} {w : Word}

theorem nil : UnitWord 𝓥 k r ε S [] := ⟨by simp, by simp, by simp, by simp, by simp⟩

theorem sublist {s : Word} (h : UnitWord 𝓥 k r ε S w) (hs : s.Sublist w) : UnitWord 𝓥 k r ε S s :=
  ⟨hs.length_le.trans h.len, fun p hp => h.label p (hs.subset hp), fun p hp => h.supp p (hs.subset hp),
    fun p hp => h.norm p (hs.subset hp), h.sep.sublist hs⟩

theorem mono (h : UnitWord 𝓥 k r ε S w) (hr : r' ≤ r) (hS : S ⊆ S') : UnitWord 𝓥 k r' ε S' w :=
  ⟨h.len, h.label, fun p hp => (h.supp p hp).trans hS, fun p hp j hj => h.norm p hp j (hj.trans hr), h.sep⟩

theorem shift (h : UnitWord 𝓥 k r ε S w) (v : E4) (hS : ∀ x, x - v ∈ S → x ∈ S') :
    UnitWord 𝓥 k r ε S' (w.map (shiftM v)) where
  len := by simpa using h.len
  label p hp := by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact h.label q hq
  supp p hp x hx := by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact hS x (h.supp q hq (shiftT_supp hx))
  norm p hp j hj := by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact (shiftT_norm v q.2 j).trans (h.norm q hq j hj)
  sep := by
    rw [List.pairwise_map]
    refine h.sep.imp fun {p q} hpq x hx y hy => ?_
    simpa using hpq _ (shiftT_supp hx) _ (shiftT_supp hy)

theorem refl {θ : Fin 4 → Label → Label} {μ : Fin 4} (h : UnitWord 𝓥 k r ε S w) (hθ : ∀ V ∈ 𝓥, θ μ V ∈ 𝓥)
    (hS : ∀ x, flip μ x ∈ S → x ∈ S') : UnitWord 𝓥 k r ε S' (reflW θ μ w) where
  len := by simpa [reflW] using h.len
  label p hp := by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hp)
    exact hθ _ (h.label q hq)
  supp p hp x hx := by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hp)
    exact hS x (h.supp q hq (reflT_supp hx))
  norm p hp j hj := by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hp)
    exact (reflT_norm μ q.2 j).trans (h.norm q hq j hj)
  sep := by
    unfold reflW
    rw [List.pairwise_reverse, List.pairwise_map]
    refine h.sep.imp fun {p q} hpq x hx y hy => ?_
    have := hpq.symm _ (reflT_supp hx) _ (reflT_supp hy)
    rwa [← map_sub, LinearIsometryEquiv.norm_map] at this

end UnitWord

theorem reflW_reflW {θ : Fin 4 → Label → Label} {μ : Fin 4} {w : Word} (h : ∀ p ∈ w, θ μ (θ μ p.1) = p.1) :
    reflW θ μ (reflW θ μ w) = w := by
  unfold reflW
  rw [List.map_reverse, List.reverse_reverse, List.map_map]
  refine (List.map_congr_left fun p hp => ?_).trans (List.map_id w)
  simp [reflM, reflT_reflT, h p hp]

/-! ## Cells -/

/-- The cell `ℓ(n + [0,1]⁴)` without a margin `δ` at its faces. -/
def cell (ℓ δ : ℝ) (n : Fin 4 → ℤ) : Set E4 :=
  {x | ∀ μ, ℓ * n μ + δ ≤ x μ ∧ x μ ≤ ℓ * (n μ + 1) - δ}

/-- A product of one unit word in each cell of `B`, in any order. -/
def Filled (𝓥 : Finset Label) (k r : ℕ) (ε ℓ δ : ℝ) (B : Finset (Fin 4 → ℤ)) (w : Word) : Prop :=
  ∃ c : (Fin 4 → ℤ) → Word, (∀ n ∈ B, UnitWord 𝓥 k r ε (cell ℓ δ n) (c n)) ∧
    (w : Multiset Mark) = ∑ n ∈ B, (c n : Multiset Mark)

namespace Filled
variable {𝓥 : Finset Label} {k r : ℕ} {ε ℓ δ : ℝ} {B B' : Finset (Fin 4 → ℤ)} {w w' : Word}

theorem nil : Filled 𝓥 k r ε ℓ δ B [] := ⟨fun _ => [], fun _ _ => UnitWord.nil, by simp⟩

theorem one {n : Fin 4 → ℤ} (h : UnitWord 𝓥 k r ε (cell ℓ δ n) w) : Filled 𝓥 k r ε ℓ δ {n} w :=
  ⟨fun _ => w, fun m hm => by rw [Finset.mem_singleton.1 hm]; exact h, by simp⟩

theorem empty (h : Filled 𝓥 k r ε ℓ δ ∅ w) : w = [] := by
  obtain ⟨c, -, h⟩ := h; simpa using h

theorem append (h : Filled 𝓥 k r ε ℓ δ B w) (h' : Filled 𝓥 k r ε ℓ δ B' w') (hd : Disjoint B B') :
    Filled 𝓥 k r ε ℓ δ (B ∪ B') (w ++ w') := by
  classical
  obtain ⟨c, h1, h2⟩ := h
  obtain ⟨c', h1', h2'⟩ := h'
  have hB' : ∀ n ∈ B', n ∉ B := fun n hn h => (Finset.disjoint_left.1 hd h) hn
  refine ⟨fun n => if n ∈ B then c n else c' n, fun n hn => ?_, ?_⟩
  · by_cases e : n ∈ B
    · simp only [e, if_true]; exact h1 n e
    · simp only [e, if_false]; exact h1' n ((Finset.mem_union.1 hn).resolve_left e)
  · rw [Finset.sum_union hd, ← Multiset.coe_add, h2, h2']
    congr 1
    · exact Finset.sum_congr rfl fun n hn => by simp [hn]
    · exact Finset.sum_congr rfl fun n hn => by simp [hB' n hn]

theorem split (h : Filled 𝓥 k r ε ℓ δ (B ∪ B') w) (hd : Disjoint B B') :
    ∃ u v, Filled 𝓥 k r ε ℓ δ B u ∧ Filled 𝓥 k r ε ℓ δ B' v ∧ w.Perm (u ++ v) := by
  obtain ⟨c, h1, h2⟩ := h
  refine ⟨B.toList.flatMap c, B'.toList.flatMap c, ⟨c, fun n hn => h1 n (Finset.mem_union_left _ hn), ?_⟩,
    ⟨c, fun n hn => h1 n (Finset.mem_union_right _ hn), ?_⟩, ?_⟩
  · rw [← Multiset.coe_bind, Finset.coe_toList]; rfl
  · rw [← Multiset.coe_bind, Finset.coe_toList]; rfl
  · rw [← Multiset.coe_eq_coe, h2, Finset.sum_union hd, ← Multiset.coe_add, ← Multiset.coe_bind,
      ← Multiset.coe_bind, Finset.coe_toList, Finset.coe_toList]
    rfl

theorem mono (h : Filled 𝓥 k r ε ℓ δ B w) (hB : B ⊆ B') : Filled 𝓥 k r ε ℓ δ B' w := by
  have := append h (nil (B := B' \ B)) Finset.disjoint_sdiff
  rwa [Finset.union_sdiff_of_subset hB, List.append_nil] at this

/-- The cells are mapped by an injective map. -/
theorem image {f : Mark → Mark} {g : (Fin 4 → ℤ) → Fin 4 → ℤ} (hg : Function.Injective g)
    (hf : ∀ n u, UnitWord 𝓥 k r ε (cell ℓ δ n) u → ∃ v : Word, v.Perm (u.map f) ∧ UnitWord 𝓥 k r ε (cell ℓ δ (g n)) v)
    (h : Filled 𝓥 k r ε ℓ δ B w) {w' : Word} (hw : w'.Perm (w.map f)) :
    Filled 𝓥 k r ε ℓ δ (B.image g) w' := by
  classical
  obtain ⟨c, h1, h2⟩ := h
  choose! v hv using hf
  refine ⟨fun m => v (Function.invFun g m) (c (Function.invFun g m)), fun m hm => ?_, ?_⟩
  · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hm
    beta_reduce
    rw [Function.leftInverse_invFun hg n]
    exact (hv n _ (h1 n hn)).2
  · rw [Finset.sum_image fun a _ b _ e => hg e, Multiset.coe_eq_coe.2 hw, ← Multiset.map_coe, h2,
      ← Multiset.coe_mapAddMonoidHom, map_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    beta_reduce
    rw [Function.leftInverse_invFun hg n, Multiset.coe_mapAddMonoidHom, Multiset.map_coe]
    exact (Multiset.coe_eq_coe.2 (hv n _ (h1 n hn)).1).symm

theorem mem (h : Filled 𝓥 k r ε ℓ δ B w) {p : Mark} (hp : p ∈ w) :
    ∃ n ∈ B, p.1 ∈ 𝓥 ∧ tsupport p.2 ⊆ cell ℓ δ n := by
  obtain ⟨c, h1, h2⟩ := h
  have : p ∈ (w : Multiset Mark) := hp
  rw [h2, Finset.mem_sum] at this
  obtain ⟨n, hn, hp⟩ := this
  exact ⟨n, hn, (h1 n hn).label p hp, (h1 n hn).supp p hp⟩

end Filled

/-! ## The chessboard estimate -/

section chessboard

/-- The box of cells with corner `lo` and `b μ` cells on the axis `μ`. -/
def box (lo : Fin 4 → ℤ) (b : Fin 4 → ℕ) : Finset (Fin 4 → ℤ) :=
  Fintype.piFinset fun μ => Finset.Ico (lo μ) (lo μ + b μ)

theorem mem_box {lo : Fin 4 → ℤ} {b : Fin 4 → ℕ} {n : Fin 4 → ℤ} :
    n ∈ box lo b ↔ ∀ μ, lo μ ≤ n μ ∧ n μ < lo μ + b μ := by
  simp [box]

/-- All cells of the torus, which has `2H` cells on each axis. -/
def grid (H : ℕ) : Finset (Fin 4 → ℤ) := box (fun _ => -(H : ℤ)) fun _ => 2 * H

/-- The box lies in the torus and does not cross the seam. -/
def Fits (H : ℕ) (lo : Fin 4 → ℤ) (b : Fin 4 → ℕ) : Prop := ∀ μ, -(H : ℤ) ≤ lo μ ∧ lo μ + b μ ≤ H

theorem Fits.sub {H : ℕ} {lo b} (h : Fits H lo b) : box lo b ⊆ grid H := by
  intro n hn
  rw [grid, mem_box]
  rw [mem_box] at hn
  intro μ
  have := h μ; have := hn μ
  push_cast
  omega

/-- The chessboard estimate for a function `L ≥ 0` on words. -/
structure Chess (θ : Fin 4 → Label → Label) (𝓥 : Finset Label) (k r H : ℕ) (ε ℓ δ K : ℝ) (L : Word → ℝ) :
    Prop where
  hK : 1 ≤ K
  nonneg : ∀ w, 0 ≤ L w
  nil : L [] ≤ 1
  perm : ∀ B ⊆ grid H, ∀ w w', Filled 𝓥 k r ε ℓ δ B w → w.Perm w' → L w = L w'
  shift : ∀ (B : Finset (Fin 4 → ℤ)) (m : Fin 4 → ℤ), B ⊆ grid H → B.image (· + m) ⊆ grid H → ∀ w,
    Filled 𝓥 k r ε ℓ δ B w →
      L (w.map (shiftM ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun μ => ℓ * m μ))) = L w
  schwarz : ∀ (μ : Fin 4) (A : Finset (Fin 4 → ℤ)), A ⊆ grid H → (∀ n ∈ A, 0 ≤ n μ) → ∀ a b,
    Filled 𝓥 k r ε ℓ δ A a → Filled 𝓥 k r ε ℓ δ A b →
      L (reflW θ μ a ++ b) ^ 2 ≤ L (reflW θ μ a ++ a) * L (reflW θ μ b ++ b)
  full : ∀ w, Filled 𝓥 k r ε ℓ δ (grid H) w → L w ≤ K ^ (2 * H) ^ 4
  theta : ∀ μ, ∀ V ∈ 𝓥, θ μ V ∈ 𝓥 ∧ θ μ (θ μ V) = V

variable {θ : Fin 4 → Label → Label} {𝓥 : Finset Label} {k r H : ℕ} {ε ℓ δ K : ℝ} {L : Word → ℝ}

/-- Reflection of a cell. -/
def flipCell (μ : Fin 4) (n : Fin 4 → ℤ) : Fin 4 → ℤ := fun ν => if ν = μ then -1 - n ν else n ν

theorem flipCell_inj (μ : Fin 4) : Injective (flipCell μ) := by
  intro a b h
  funext ν
  have := congrFun h ν
  simp only [flipCell] at this
  split at this <;> omega

theorem cell_flip {μ : Fin 4} {n : Fin 4 → ℤ} {x : E4} (h : flip μ x ∈ cell ℓ δ n) : x ∈ cell ℓ δ (flipCell μ n) := by
  intro ν
  have := h ν
  rw [flip_apply] at this
  simp only [flipCell]
  split at this
  · next e =>
    rw [if_pos e]; push_cast
    constructor <;> nlinarith [this.1, this.2]
  · next e => rw [if_neg e]; exact this

theorem Filled.shift {B : Finset (Fin 4 → ℤ)} {w : Word} (h : Filled 𝓥 k r ε ℓ δ B w) (m : Fin 4 → ℤ) :
    Filled 𝓥 k r ε ℓ δ (B.image (· + m))
      (w.map (shiftM ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun μ => ℓ * m μ))) := by
  refine h.image (add_left_injective m) (fun n u hu => ⟨_, List.Perm.refl _, hu.shift _ fun x hx μ => ?_⟩)
    (List.Perm.refl _)
  have := hx μ
  simp only [PiLp.sub_apply, WithLp.equiv_symm_pi_apply] at this
  simp only [Pi.add_apply]; push_cast
  constructor <;> nlinarith [this.1, this.2]

theorem Filled.refl {B : Finset (Fin 4 → ℤ)} {w : Word} {μ : Fin 4} (hθ : ∀ V ∈ 𝓥, θ μ V ∈ 𝓥)
    (h : Filled 𝓥 k r ε ℓ δ B w) : Filled 𝓥 k r ε ℓ δ (B.image (flipCell μ)) (reflW θ μ w) :=
  h.image (f := reflM θ μ) (flipCell_inj μ)
    (fun _ u hu => ⟨reflW θ μ u, List.reverse_perm _, hu.refl hθ fun _ hx => cell_flip hx⟩) (List.reverse_perm _)

namespace Chess
variable (h : Chess θ 𝓥 k r H ε ℓ δ K L)

/-- Words that fill a box with sides `b`, at any place. -/
def Words (𝓥 : Finset Label) (k r H : ℕ) (ε ℓ δ : ℝ) (b : Fin 4 → ℕ) :=
  {x : (Fin 4 → ℤ) × Word // Fits H x.1 b ∧ Filled 𝓥 k r ε ℓ δ (box x.1 b) x.2}

/-- The largest value on boxes with sides `b`. -/
def top (𝓥 : Finset Label) (k r H : ℕ) (ε ℓ δ : ℝ) (L : Word → ℝ) (b : Fin 4 → ℕ) : ℝ :=
  ⨆ x : Words 𝓥 k r H ε ℓ δ b, L x.1.2

include h in
theorem bdd (b : Fin 4 → ℕ) : BddAbove (Set.range fun x : Words 𝓥 k r H ε ℓ δ b => L x.1.2) := by
  refine ⟨K ^ (2 * H) ^ 4, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact h.full _ (x.2.2.mono x.2.1.sub)

include h in
theorem le_top {lo : Fin 4 → ℤ} {b : Fin 4 → ℕ} {w : Word} (hf : Fits H lo b)
    (hw : Filled 𝓥 k r ε ℓ δ (box lo b) w) : L w ≤ top 𝓥 k r H ε ℓ δ L b :=
  le_ciSup (f := fun x : Words 𝓥 k r H ε ℓ δ b => L x.1.2) (h.bdd b) ⟨(lo, w), hf, hw⟩

include h in
theorem top_nonneg (b : Fin 4 → ℕ) : 0 ≤ top 𝓥 k r H ε ℓ δ L b := Real.iSup_nonneg fun _ => h.nonneg _

theorem box_split (lo : Fin 4 → ℤ) (b : Fin 4 → ℕ) (μ : Fin 4) (a c : ℕ) :
    box (update lo μ (-a)) (update b μ (a + c)) = box (update lo μ (-a)) (update b μ a) ∪ box (update lo μ 0) (update b μ c) ∧
      Disjoint (box (update lo μ (-a)) (update b μ a)) (box (update lo μ 0) (update b μ c)) := by
  constructor
  · ext n
    simp only [Finset.mem_union, mem_box]
    constructor
    · intro hn
      have h1 := hn μ
      simp only [update_self] at h1
      push_cast at h1
      by_cases e : n μ < 0
      · refine Or.inl fun ν => ?_
        by_cases eν : ν = μ
        · subst eν; simp only [update_self]; omega
        · have := hn ν; simpa [update_of_ne eν] using this
      · refine Or.inr fun ν => ?_
        by_cases eν : ν = μ
        · subst eν; simp only [update_self]; omega
        · have := hn ν; simpa [update_of_ne eν] using this
    · rintro (hn | hn) <;> intro ν <;> have := hn ν <;> by_cases eν : ν = μ
      · subst eν; simp only [update_self] at this ⊢; push_cast; omega
      · simpa [update_of_ne eν] using this
      · subst eν; simp only [update_self] at this ⊢; push_cast; omega
      · simpa [update_of_ne eν] using this
  · rw [Finset.disjoint_left]
    intro n h1 h2
    have h1 := (mem_box.1 h1) μ
    have h2 := (mem_box.1 h2) μ
    simp only [update_self] at h1 h2
    omega

theorem box_flip (lo : Fin 4 → ℤ) (b : Fin 4 → ℕ) (μ : Fin 4) (a : ℕ) :
    (box (update lo μ 0) (update b μ a)).image (flipCell μ) = box (update lo μ (-a)) (update b μ a) := by
  ext n
  simp only [Finset.mem_image, mem_box]
  constructor
  · rintro ⟨m, hm, rfl⟩ ν
    have := hm ν
    by_cases eν : ν = μ
    · subst eν; simp only [update_self, flipCell, if_true] at this ⊢; omega
    · simpa [update_of_ne eν, flipCell, eν] using this
  · intro hn
    refine ⟨flipCell μ n, fun ν => ?_, ?_⟩
    · have := hn ν
      by_cases eν : ν = μ
      · subst eν; simp only [update_self, flipCell, if_true] at this ⊢; omega
      · simpa [update_of_ne eν, flipCell, eν] using this
    · funext ν; simp only [flipCell]; split <;> omega

theorem box_flip' (lo : Fin 4 → ℤ) (b : Fin 4 → ℕ) (μ : Fin 4) (a : ℕ) :
    (box (update lo μ (-a)) (update b μ a)).image (flipCell μ) = box (update lo μ 0) (update b μ a) := by
  rw [← box_flip, Finset.image_image]
  have : flipCell μ ∘ flipCell μ = id := by
    funext n ν; simp only [comp, flipCell, id]; split <;> omega
  rw [this, Finset.image_id]

include h in
/-- The reflected word and the word fill the doubled box. -/
theorem double {lo : Fin 4 → ℤ} {b : Fin 4 → ℕ} {μ : Fin 4} {a c : ℕ} (ha : a ≤ H) (hf : Fits H lo (update b μ c)) {w : Word}
    (hw : Filled 𝓥 k r ε ℓ δ (box (update lo μ 0) (update b μ a)) w) :
    L (reflW θ μ w ++ w) ≤ top 𝓥 k r H ε ℓ δ L (update b μ (2 * a)) := by
  refine h.le_top (lo := update lo μ (-a)) (fun ν => ?_) ?_
  · by_cases eν : ν = μ
    · subst eν; simp only [update_self]; push_cast; omega
    · have := hf ν; simpa [update_of_ne eν] using this
  · rw [two_mul, (box_split lo b μ a a).1]
    refine Filled.append ?_ hw (box_split lo b μ a a).2
    rw [← box_flip]
    exact hw.refl fun V hV => (h.theta μ V hV).1

include h in
theorem split (b : Fin 4 → ℕ) (μ : Fin 4) {a c : ℕ} (ha : a ≤ H) (hc : c ≤ H) :
    top 𝓥 k r H ε ℓ δ L (update b μ (a + c)) ^ 2 ≤
      top 𝓥 k r H ε ℓ δ L (update b μ (2 * a)) * top 𝓥 k r H ε ℓ δ L (update b μ (2 * c)) := by
  rw [← Real.le_sqrt (h.top_nonneg _) (mul_nonneg (h.top_nonneg _) (h.top_nonneg _))]
  refine Real.iSup_le (fun x => ?_) (Real.sqrt_nonneg _)
  obtain ⟨⟨lo, w⟩, hf, hw⟩ := x
  refine Real.le_sqrt_of_sq_le ?_
  dsimp only at hf hw ⊢
  -- move the plane to 0
  set m : Fin 4 → ℤ := update 0 μ (-a - lo μ) with hm
  have hb : (box lo (update b μ (a + c))).image (· + m) = box (update lo μ (-a)) (update b μ (a + c)) := by
    ext n
    simp only [Finset.mem_image, mem_box]
    constructor
    · rintro ⟨n, hn, rfl⟩ ν
      have := hn ν
      by_cases eν : ν = μ
      · subst eν; simp only [update_self, hm, Pi.add_apply] at this ⊢; omega
      · simpa [update_of_ne eν, hm] using this
    · intro hn
      refine ⟨n - m, fun ν => ?_, by simp⟩
      have := hn ν
      by_cases eν : ν = μ
      · subst eν; simp only [update_self, hm, Pi.sub_apply] at this ⊢; omega
      · simpa [update_of_ne eν, hm] using this
  have hf' : Fits H (update lo μ (-a)) (update b μ (a + c)) := fun ν => by
    by_cases eν : ν = μ
    · subst eν; simp only [update_self]; push_cast; omega
    · have := hf ν; simpa [update_of_ne eν] using this
  have h1 := h.shift _ m hf.sub (hb ▸ hf'.sub) w hw
  have hw1 := hw.shift m
  rw [hb] at hw1
  rw [← h1]
  generalize List.map _ w = w1 at hw1 ⊢
  rw [(box_split lo b μ a c).1] at hw1
  obtain ⟨u, v, hu, hv, hp⟩ := hw1.split (box_split lo b μ a c).2
  have hu' := hu.refl (μ := μ) fun V hV => (h.theta μ V hV).1
  rw [box_flip'] at hu'
  have huu : reflW θ μ (reflW θ μ u) = u := reflW_reflW fun p hp => by
    obtain ⟨n, -, hV, -⟩ := hu.mem hp
    exact (h.theta μ _ hV).2
  rw [h.perm _ (by rw [← (box_split lo b μ a c).1]; exact hf'.sub) w1 _ hw1 hp]
  -- both words lie in the half
  let A := box (update lo μ 0) (update b μ (max a c))
  have hsub : ∀ d ≤ max a c, box (update lo μ 0) (update b μ d) ⊆ A := fun d hd n hn => by
    rw [mem_box] at hn ⊢
    intro ν
    have := hn ν
    by_cases eν : ν = μ
    · subst eν; simp only [update_self] at this ⊢; push_cast; omega
    · simpa [update_of_ne eν] using this
  have hA : A ⊆ grid H := Fits.sub fun ν => by
    by_cases eν : ν = μ
    · subst eν; simp only [update_self]; push_cast; omega
    · have := hf ν; simpa [update_of_ne eν] using this
  have hA' : ∀ n ∈ A, 0 ≤ n μ := fun n hn => by
    have := (mem_box.1 hn) μ
    simp only [update_self] at this; exact this.1
  have h2 := h.schwarz μ A hA hA' _ v (hu'.mono (hsub a (le_max_left _ _))) (hv.mono (hsub c (le_max_right _ _)))
  rw [huu] at h2
  refine h2.trans (mul_le_mul ?_ (h.double hc hf hv) (h.nonneg _) (h.top_nonneg _))
  have h3 := h.double ha hf hu'
  rwa [huu] at h3

include h in
theorem axis (b : Fin 4 → ℕ) (μ : Fin 4) (hH : 1 ≤ H) {M : ℝ} (hM : 1 ≤ M)
    (hb : top 𝓥 k r H ε ℓ δ L (update b μ (2 * H)) ≤ M ^ (2 * H)) :
    top 𝓥 k r H ε ℓ δ L (update b μ 1) ≤ M := by
  have := chess_line (p := fun c => top 𝓥 k r H ε ℓ δ L (update b μ c)) hM (fun _ => h.top_nonneg _) ?_ hb
    (fun a c ha hc => h.split b μ ha hc) 1 (by omega)
  · simpa using this
  · refine Real.iSup_le (fun x => ?_) zero_le_one
    obtain ⟨⟨lo, w⟩, hf, hw⟩ := x
    have h0 : box lo (update b μ 0) = ∅ := by
      rw [Finset.eq_empty_iff_forall_not_mem]
      intro n hn
      have := (mem_box.1 hn) μ
      simp only [update_self] at this; push_cast at this; omega
    dsimp only at hw ⊢
    rw [h0] at hw
    rw [hw.empty]
    exact h.nil

include h in
/-- **One cell.** -/
theorem one_cell (hH : 1 ≤ H) {w : Word} (hw : UnitWord 𝓥 k r ε (cell ℓ δ 0) w) : L w ≤ K := by
  have hK := h.hK
  let b : ℕ → Fin 4 → ℕ := fun j μ => if μ.val < j then 1 else 2 * H
  have key : ∀ j ≤ 4, top 𝓥 k r H ε ℓ δ L (b j) ≤ K ^ (2 * H) ^ (4 - j) := by
    intro j
    induction j with
    | zero =>
      intro _
      have : b 0 = fun _ => 2 * H := by funext μ; simp [b]
      rw [this]
      exact Real.iSup_le (fun x => h.full _ (x.2.2.mono x.2.1.sub)) (by positivity)
    | succ j ih =>
      intro hj
      let μ : Fin 4 := ⟨j, by omega⟩
      have e1 : b j = update (b j) μ (2 * H) := by rw [eq_comm, update_eq_self_iff]; simp [b, μ]
      have e2 : b (j + 1) = update (b j) μ 1 := by
        funext ν
        by_cases eν : ν = μ
        · subst eν; simp [b, μ]
        · have : ν.val ≠ j := fun e => eν (Fin.ext e)
          rw [update_of_ne eν]; simp only [b]
          congr 1; simp only [eq_iff_iff]; omega
      rw [e2]
      refine h.axis _ μ hH (one_le_pow₀ hK) ?_
      rw [← e1, ← pow_mul, ← pow_succ]
      convert ih (by omega) using 3
      omega
  have h4 := key 4 le_rfl
  rw [Nat.sub_self, pow_zero, pow_one] at h4
  refine le_trans (h.le_top (lo := 0) (fun μ => ?_) ?_) h4
  · simp [b]; omega
  · have : box 0 (b 4) = {0} := by
      ext n
      simp only [mem_box, Finset.mem_singleton]
      constructor
      · intro hn; funext μ; have := hn μ; simp [b] at this; simp; omega
      · rintro rfl μ; simp [b]
    rw [this]
    exact Filled.one hw

end Chess

end chessboard

/-! ## Words on the lattice -/

/-- The product of `smear - z` over a word. -/
def wordObs {tr : Trajectory} (R : Renormalization tr) (z : ℕ → ℕ → Label → Test → ℂ) (i N : ℕ) (w : Word)
    (U : Config (tr.size i N)) : Obs (tr.size i N) :=
  (w.map fun p => R.smear i N p.1 p.2 U - algebraMap ℂ _ (z i N p.1 p.2)).prod

/-- The normalized expectation of a word. The scalar subtraction `z` is the one of the notes. `R.corr` has
instead the exact mean value of each field as subtraction. -/
def wordVal {tr : Trajectory} (R : Renormalization tr) (z : ℕ → ℕ → Label → Test → ℂ) (i N : ℕ) (w : Word) : ℂ :=
  expect (tr.β i N) (tr.m i N) (wordObs R z i N w)

/-- The same integral before the division by the vacuum. -/
def wordInt {tr : Trajectory} (R : Renormalization tr) (z : ℕ → ℕ → Label → Test → ℂ) (i N : ℕ) (w : Word) : ℂ :=
  ∫ U, (gaugeDensity (tr.β i N) U : ℂ) * berezin U (tr.m i N) (wordObs R z i N w U) ∂linkMeasure (tr.size i N)

/-- The vacuum integral. -/
def vac (tr : Trajectory) (i N : ℕ) : ℂ := denominator (n := tr.size i N) (tr.β i N) (tr.m i N)

/-- The same lattices and couplings with gluino mass exactly 0. -/
def massless (tr : Trajectory) : Trajectory :=
  { tr with m := fun _ _ => 0, m_nonneg := fun _ _ => le_rfl, m_lim := fun i K => by simp }

/-- The data of the massless notes on the lattices of `tr`: the renormalization `R` without the scalar, the
scalar `z`, a set `G` of generating labels, the reflections `θ` of labels (`θ 0` is the time axis), and the
spacing `a₀` of the first lattice. -/
structure Notes (tr : Trajectory) where
  R : Renormalization (massless tr)
  z : ℕ → ℕ → Label → Test → ℂ
  G : Set Label
  θ : Fin 4 → Label → Label
  a₀ : ℝ

variable {tr : Trajectory}

/-- **Leaf B1, grid.** The first lattice spacing `a₀` of the notes is a multiple of each `a N`, and long
periods are cut into an even number of cells of side `2 m a₀`, with `m` as large as we want.
Paper: OA `overlap_schedule_common_dec26.md` (1), (4), OA `overlap_schedule_limits_dec26.md` §3 (periods `3^i`, cells
`3^k / 2^q`, `1/a₀ = 32·3^j`). Elementary for the trajectory of the notes. The trajectory must be the one that also
serves `VacuumEnergyZero` and `XiNonzero` (OA `overlap_gap_application_dec27.md` §1). Owner: nobody. -/
structure Grid (D : Notes tr) : Prop where
  pos : 0 < D.a₀
  sites : ∀ᶠ N in atTop, ∃ q : ℕ, D.a₀ = q * tr.a N
  cells : ∀ x : ℝ, ∃ m : ℕ, x < m * D.a₀ ∧ ∀ᶠ i in atTop, ∃ H : ℕ, tr.side i = 2 * H * (2 * m * D.a₀)

/-- One field of the notes minus its scalar. -/
def centered (D : Notes tr) (i N : ℕ) (p : Mark) (U : Config ((massless tr).size i N)) :
    Obs ((massless tr).size i N) :=
  D.R.smear i N p.1 p.2 U - algebraMap ℂ _ (D.z i N p.1 p.2)

/-- **Step B2, conventions; a theorem for a covariant renormalization (`OneMap.conventions_of_covariant`).** The generating labels `G` (monomials in the links, the gluino and their
differences, with a definite parity, times the phases `±1, ±i`) span all labels, and the reflections act on finite sets of
them. `D.θ` is not asked to be linear; the reflection of the notes is antilinear, and a linear one cannot satisfy
`theta_theta` together with `ReflectionPositive`. The scalar is linear in the test function, and 0 for an odd label. That two fields commute or anticommute inside a word is proved from this
(`Conventions.perm`, file `Exchange`). It holds only under the integral, not in the free algebra `Obs`.
Paper: OA `overlap_schedule_products_dec26.md` §§1-3 (the prescription), OA `overlap_antiperiodic_hierarchy_dec25.md`
§4 (`Θ² = 1`). That one renormalization `D.R` of our type exists: `OneMap.exists_covariant`. -/
structure Conventions (D : Notes tr) : Prop where
  span : Submodule.span ℂ D.G = ⊤
  theta_theta : ∀ μ, ∀ V ∈ D.G, D.θ μ (D.θ μ V) = V
  orbit : ∀ V ∈ D.G, ∃ 𝓥 : Finset Label, V ∈ 𝓥 ∧ (∀ W ∈ 𝓥, W ∈ D.G) ∧ ∀ μ, ∀ W ∈ 𝓥, D.θ μ W ∈ 𝓥
  parity : ∀ V ∈ D.G, ∃ p : ZMod 2, (∀ i N γ, D.R.ren i N V γ ∈ Exchange.RawPar p) ∧
    (p ≠ 0 → ∀ i N f, D.z i N V f = 0)
  linear : ∀ i N V, IsLinearMap ℂ (D.z i N V)

/-- A field of the notes has a definite parity. -/
theorem Conventions.par {D : Notes tr} (hC : Conventions D) {V : Label} (hV : V ∈ D.G) :
    ∃ p : ZMod 2, ∀ i N f U, centered D i N (V, f) U ∈ Exchange.Par ((massless tr).size i N) p := by
  obtain ⟨p, h, hz⟩ := hC.parity V hV
  refine ⟨p, fun i N f U => sub_mem (Exchange.smear_par D.R i N (h i N) f U) ?_⟩
  by_cases hp : p = 0
  · subst hp; exact Exchange.Par.scalar _
  · rw [hz hp, map_zero]; exact zero_mem _

/-- The supports stay in the period box, at distance `δ` from the seam. -/
def Inside (tr : Trajectory) (i : ℕ) (δ : ℝ) (w : Word) : Prop :=
  ∀ p ∈ w, ∀ x ∈ tsupport p.2, ∀ μ, |x μ| ≤ tr.side i / 2 - δ

/-- **Leaf B3, translations.** Words may be translated by the vectors of `a₀ ℤ⁴`, exactly and at finite cutoff.
Paper: OA `overlap_schedule_translations_dec26.md` (3) for the fields and (4) for the scalar. With the averaged scalar of
its §2 this holds for all lattice vectors. Owner: upstream, see `WANTED.md`. Closest merged theorem: none was found for the
integral `expect` (Haar measure and Berezin integral of U01, with the spin sign at the seam). -/
def GridTranslation (D : Notes tr) : Prop :=
  ∀ᶠ i in atTop, ∀ (𝓥 : Finset Label) (δ : ℝ) (q : Fin 4 → ℤ), (∀ V ∈ 𝓥, V ∈ D.G) → 0 < δ →
    ∀ᶠ N in atTop, ∀ w : Word, (∀ p ∈ w, p.1 ∈ 𝓥) → Inside tr i δ w →
      Inside tr i δ (w.map (shiftM ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun μ => D.a₀ * q μ))) →
      wordVal D.R D.z i N (w.map (shiftM ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun μ => D.a₀ * q μ))) =
        wordVal D.R D.z i N w

/-- **Leaf B4, reflection positivity in the cutoff limit, mass 0.** For words in the positive half the matrix of
the reflected products is positive up to an error that tends to 0 with the cutoff. Nothing is claimed at a
finite cutoff: the notes say that the overlap action has no such positivity.
Paper: OA `overlap_schedule_reflection_dec26.md` §1, Claim (1), and §5 (13), (14); conditional on the November manuscript.
The notes have the plane at `(k + 1/2) a₀`; here it is the coordinate plane 0. One needs a translation by lattice
vectors, so the averaged scalar of Translations §2, and a shift by `a/2` that vanishes in the limit; this last step is
**not written in the notes**. Owner: nobody. Closest merged theorem: none for the overlap action. -/
def ReflectionPositive (D : Notes tr) : Prop :=
  ∀ᶠ i in atTop, ∀ (μ : Fin 4) (δ : ℝ), 0 < δ → ∀ (n : ℕ) (w : Fin n → Word),
    (∀ s, (∀ p ∈ w s, p.1 ∈ D.G) ∧ Inside tr i δ (w s) ∧ (∀ p ∈ w s, ∀ x ∈ tsupport p.2, δ ≤ x μ) ∧
      (w s).Pairwise (Sep δ)) →
    ∀ (c : Fin n → ℂ) (η : ℝ), 0 < η → ∀ᶠ N in atTop, ∃ t : ℝ, 0 ≤ t ∧
      ‖∑ s, ∑ s', star (c s) * c s' * wordVal D.R D.z i N (reflW D.θ μ (w s) ++ w s') - t‖ ≤ η

/-- **Step B5 of leaf B6, lower bound of the vacuum, mass 0.** `u` is the logarithm of the scalar factor that the notes take out of
the partition function. This is a step and not a leaf: `u = log ‖Z‖` makes it true (`Model.vacuumLower_free`). `C` depends on neither the period nor the cutoff.
Paper: OA `overlap_schedule_common_dec26.md` §1 (3), at the first level; conditional on the November manuscript.
Owner: U03 (#1721, `B1/U03-851-original-fixed-ratio-all-scale-entropy-normalized-physical-partition-bound-dec30.md`).
Closest merged theorem: that packet, on paper; it takes the Common lower bound as an input. No Lean. -/
def VacuumLower (u : ℕ → ℕ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ i in atTop, ∀ᶠ N in atTop,
    Real.exp (u i N - C * tr.side i ^ 4) ≤ ‖vac (massless tr) i N‖

/-- **Step of leaf B6, the filled torus before the division, mass 0.** The integral of a word with at most `k` fields in each cell of the
torus, before the division, is at most `e^u K^(number of cells)`. The same `u` as in `VacuumLower`. For the empty word
this is the upper bound of the partition function.
Paper: OA `overlap_schedule_limits_dec26.md` §3 (2)-(7) proves the bound for fields in every cell, already divided by the partition
function, from the renormalization group estimates of U03 and U04. Those estimates are not proved unconditionally.
#1766 (merged, `mass_gap_u04_filled_cells_20261229`) proves in Lean the steps after those estimates (`XuGap.Filled.cell_numerator`). Missing are the actual expansion, with entries,
sheets and terms fixed by definitions (on paper: `post100_actual_physical_source33_20261230/B7`), its identity with this integral, and the
estimates in its `Sources` and `Account`. A separate obligation about the chosen `D.R`: the single field of the notes is `D.R.smear` minus `D.z`. "There is a representation" is no
smaller statement: with one entry that carries all labels it is equivalent to this bound.
Owner: U03 and U04 (#1721, #1724, #1726; #1719 is open). Closest merged theorem: the audit of that proof in #1757,
`post100_actual_physical_source27_20261230/B7/U1-1686-1713-actual-filled-every-cell-undivided-source-audit-dec30.md`, on paper. No Lean. -/
def FilledNumerator (D : Notes tr) (u : ℕ → ℕ → ℝ) : Prop :=
  ∀ (𝓥 : Finset Label) (k m : ℕ) (δ : ℝ), (∀ V ∈ 𝓥, V ∈ D.G) → 0 < m → 0 < δ → ∃ (K : ℝ) (r : ℕ),
    ∀ᶠ i in atTop, ∀ H : ℕ, tr.side i = 2 * H * (2 * m * D.a₀) → ∀ᶠ N in atTop, ∀ w : Word,
      Filled 𝓥 k r δ (2 * m * D.a₀) δ (grid H) w → ‖wordInt D.R D.z i N w‖ ≤ Real.exp (u i N) * K ^ (2 * H) ^ 4

/-- **Leaf B7, comparison of the masses.** At a fixed period the words of `R`, with the gluino mass of `tr` and the scalar
`z`, and the words of the notes, with mass 0, have the same limit. The test functions are bounded, the mass
is `a ρ` with `ρ` smaller than every power of the cutoff logarithm. The two renormalizations differ: the one for `m > 0` has
additional subtractions of lower dimension.
Paper: #1628 `mass_gap_d01_common_residual_trajectory_20261229/products.md` §4 (4) and `limits.md` §1; conditional.
Owner: D01. Closest merged theorem: that packet, on paper. No Lean. It is trivial if `tr` has mass 0 and `R` is the
renormalization of the notes (`massComparison_zero`). -/
def MassComparison (R : Renormalization tr) (z : ℕ → ℕ → Label → Test → ℂ) (D : Notes tr) : Prop :=
  ∀ (𝓥 : Finset Label) (k : ℕ) (ρ ε : ℝ), (∀ V ∈ 𝓥, V ∈ D.G) → 0 < ε → ∃ r : ℕ, ∀ᶠ i in atTop, ∀ η : ℝ, 0 < η →
    ∀ᶠ N in atTop, ∀ w : Word, UnitWord 𝓥 k r ε (Metric.closedBall 0 ρ) w →
      ‖wordVal R z i N w - wordVal D.R D.z i N w‖ ≤ η

/-! ## Division by the vacuum -/

/-- **Leaf B6, the filled torus, mass 0.** The expectation of a word with at most `k` fields in each cell of the torus is at most
`K^(number of cells)`. `K` depends on neither the period nor the cutoff. The notes prove it, conditional on the renormalization group
estimates of U03 and U04; those are the open part. It follows in two steps with one scalar `u`: `VacuumLower` and `FilledNumerator` give it by `filledCells`. There is such a `u` exactly when the leaf holds
(`Model.filled_iff`), so the two steps are not two leaves.
Paper: OA `overlap_schedule_limits_dec26.md` §3 (2)-(7) with OA `overlap_schedule_common_dec26.md` §1 (3), at a finite cutoff as here; or OA
`overlap_schedule_operators_dec26.md` Proposition 1 (11), after the cutoff limit; conditional on the November manuscript.
Owner: upstream; Dot claimed it on #1686 on 2026-12-29, so change neither this statement nor what it is made of without a note there.
Closest merged theorem: the audit of §3 (2)-(7) in #1757, on paper,
`post100_actual_physical_source27_20261230/B7/U1-1686-1713-actual-filled-every-cell-undivided-source-audit-dec30.md`.
The shift of the cell walls by `a₀/2` in that audit does not matter: the unshifted cells of the later note
`post100_actual_physical_source33_20261230/B7` are ours. -/
def FilledCells (D : Notes tr) : Prop :=
  ∀ (𝓥 : Finset Label) (k m : ℕ) (δ : ℝ), (∀ V ∈ 𝓥, V ∈ D.G) → 0 < m → 0 < δ → ∃ (K : ℝ) (r : ℕ), 1 ≤ K ∧
    ∀ᶠ i in atTop, ∀ H : ℕ, tr.side i = 2 * H * (2 * m * D.a₀) → ∀ᶠ N in atTop, ∀ w : Word,
      Filled 𝓥 k r δ (2 * m * D.a₀) δ (grid H) w → ‖wordVal D.R D.z i N w‖ ≤ K ^ (2 * H) ^ 4

theorem filledCells {D : Notes tr} {u : ℕ → ℕ → ℝ} (hv : VacuumLower (tr := tr) u) (hn : FilledNumerator D u) : FilledCells D := by
  obtain ⟨C, hv⟩ := hv
  intro 𝓥 k m δ h𝓥 hm hδ
  obtain ⟨K, r, h⟩ := hn 𝓥 k m δ h𝓥 hm hδ
  set ℓ := 2 * (m : ℝ) * D.a₀ with hℓ
  refine ⟨max 1 (|K|) * Real.exp (|C| * ℓ ^ 4), r, one_le_mul_of_one_le_of_one_le (le_max_left _ _)
    (Real.one_le_exp (by positivity)), ?_⟩
  filter_upwards [hv, h] with i h1 h2 H hH
  filter_upwards [h1, h2 H hH] with N h3 h4 w hw
  have hd : 0 < Real.exp (u i N - C * tr.side i ^ 4) := Real.exp_pos _
  have e0 : wordVal D.R D.z i N w = wordInt D.R D.z i N w / vac (massless tr) i N := rfl
  have h5 := h3
  rw [e0, norm_div, div_le_iff₀ (hd.trans_le h5)]
  have h6 : tr.side i ^ 4 = ℓ ^ 4 * ((2 * H) ^ 4 : ℕ) := by rw [hH]; push_cast; ring
  have h7 := h4 w hw
  generalize (2 * H) ^ 4 = e at h6 h7 ⊢
  calc _ ≤ _ := h7
    _ ≤ Real.exp (u i N) * max 1 |K| ^ e := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      calc _ ≤ |K ^ e| := le_abs_self _
        _ = |K| ^ e := abs_pow _ _
        _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _
    _ ≤ (max 1 |K| * Real.exp (|C| * ℓ ^ 4)) ^ e * Real.exp (u i N - C * tr.side i ^ 4) := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add, mul_comm]
      gcongr
      rw [h6]
      have : C * (ℓ ^ 4 * (e : ℝ)) ≤ |C| * (ℓ ^ 4 * (e : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by positivity)

/-! ## Limits at one period -/

/-- The order of the fields in a word changes only a phase. -/
theorem Conventions.perm {D : Notes tr} (hC : Conventions D) (i N : ℕ) {w w' : Word} (hw : ∀ p ∈ w, p.1 ∈ D.G)
    (hp : w.Perm w') : ‖wordVal D.R D.z i N w‖ = ‖wordVal D.R D.z i N w'‖ := by
  have key : ∃ s : ℂ, ‖s‖ = 1 ∧ ∀ U, wordObs D.R D.z i N w U - s • wordObs D.R D.z i N w' U ∈
      Exchange.null ((massless tr).size i N) := by
    have e : ∀ p l U, wordObs D.R D.z i N (p :: l) U = centered D i N p U * wordObs D.R D.z i N l U := fun p l U => by
      simp only [wordObs, List.map_cons, List.prod_cons]; rfl
    induction hp with
    | nil => exact ⟨1, norm_one, fun U => by rw [one_smul, sub_self]; exact zero_mem _⟩
    | cons p _ ih =>
      obtain ⟨s, hs, h⟩ := ih fun q hq => hw q (by simp [hq])
      refine ⟨s, hs, fun U => ?_⟩
      rw [e, e, ← mul_smul_comm, ← mul_sub]
      exact Exchange.null_mul_left (h U) _
    | swap p q l =>
      obtain ⟨a, ha⟩ := hC.par (hw q (by simp))
      obtain ⟨b, hb⟩ := hC.par (hw p (by simp))
      obtain ⟨s, hs, h⟩ := Exchange.exchange (n := (massless tr).size i N) a b
      refine ⟨s, hs, fun U => ?_⟩
      rw [e, e, e, e, ← mul_assoc, ← mul_assoc, ← smul_mul_assoc, ← sub_mul]
      exact Exchange.null_mul_right (h _ (ha i N q.2 U) _ (hb i N p.2 U)) _
    | trans h1 _ ih1 ih2 =>
      obtain ⟨s, hs, h⟩ := ih1 hw
      obtain ⟨s', hs', h'⟩ := ih2 fun q hq => hw q (h1.mem_iff.2 hq)
      refine ⟨s * s', by rw [norm_mul, hs, hs', one_mul], fun U => ?_⟩
      convert add_mem (h U) (Submodule.smul_mem _ s (h' U)) using 1
      rw [smul_sub, smul_smul]; abel
  obtain ⟨s, hs, h⟩ := key
  unfold wordVal
  rw [Exchange.expect_of_null h, norm_mul, hs, one_mul]

theorem wordVal_nil {tr : Trajectory} (R : Renormalization tr) (z) (i N : ℕ) : ‖wordVal R z i N []‖ ≤ 1 := by
  have : wordVal R z i N [] = vac tr i N / vac tr i N := by
    unfold wordVal expect wordObs vac
    simp only [List.map_nil, List.prod_nil, berezin_one]
    rfl
  rw [this]
  by_cases h : vac tr i N = 0
  · simp [h]
  · rw [div_self h]; simp

theorem Filled.sep {𝓥 : Finset Label} {k r : ℕ} {ℓ δ : ℝ} {B : Finset (Fin 4 → ℤ)} {w : Word} (hℓ : 0 ≤ ℓ) (hδ : 0 < δ)
    (h : Filled 𝓥 k r δ ℓ δ B w) : w.Pairwise (Sep δ) := by
  obtain ⟨c, h1, h2⟩ := h
  have hp : w.Perm (B.toList.flatMap c) := by
    rw [← Multiset.coe_eq_coe, h2, ← Multiset.coe_bind, Finset.coe_toList]; rfl
  rw [hp.pairwise_iff fun h => Sep.symm h, List.pairwise_flatMap]
  refine ⟨fun n hn => (h1 n (Finset.mem_toList.1 hn)).sep, ?_⟩
  refine (Finset.nodup_toList B).imp_of_mem fun {n n'} hn hn' hne p hp q hq x hx y hy => ?_
  obtain ⟨μ, hμ⟩ := Function.ne_iff.1 hne
  have hx := (h1 n (Finset.mem_toList.1 hn)).supp p hp hx μ
  have hy := (h1 n' (Finset.mem_toList.1 hn')).supp q hq hy μ
  refine le_trans ?_ (PiLp.norm_apply_le (x - y) μ)
  rw [PiLp.sub_apply, Real.norm_eq_abs, le_abs]
  rcases lt_or_gt_of_ne hμ with hl | hl
  · right
    have : (n μ : ℝ) + 1 ≤ n' μ := by exact_mod_cast hl
    nlinarith
  · left
    have : (n' μ : ℝ) + 1 ≤ n μ := by exact_mod_cast hl
    nlinarith

theorem inside {𝓥 : Finset Label} {k r H i : ℕ} {ℓ δ : ℝ} {B : Finset (Fin 4 → ℤ)} {w : Word} (hℓ : 0 ≤ ℓ)
    (hs : tr.side i = 2 * H * ℓ) (hB : B ⊆ grid H) (h : Filled 𝓥 k r δ ℓ δ B w) : Inside tr i δ w := by
  intro p hp x hx μ
  obtain ⟨n, hn, -, hS⟩ := h.mem hp
  have h1 := hS hx μ
  have h2 := (mem_box.1 (hB hn)) μ
  have h3 : (-H : ℝ) ≤ n μ := by exact_mod_cast h2.1
  have h4 : (n μ : ℝ) + 1 ≤ H := by have := h2.2; push_cast at this; exact_mod_cast (by omega : n μ + 1 ≤ H)
  rw [hs, abs_le]
  constructor <;> nlinarith

/-- **Limits in one cell.** The bound does not depend on the period. -/
theorem cell_limit {D : Notes tr} (hG : 0 < D.a₀) (hC : Conventions D) (hT : GridTranslation D)
    (hP : ReflectionPositive D) (hF : FilledCells D) (𝓥 : Finset Label) (k m : ℕ) (δ : ℝ)
    (h𝓥 : ∀ V ∈ 𝓥, V ∈ D.G) (hθ : ∀ μ, ∀ V ∈ 𝓥, D.θ μ V ∈ 𝓥) (hm : 0 < m) (hδ : 0 < δ) :
    ∃ (K : ℝ) (r : ℕ), 1 ≤ K ∧ ∀ᶠ i in atTop, ∀ H : ℕ, 1 ≤ H → tr.side i = 2 * H * (2 * m * D.a₀) →
      ∀ w, UnitWord 𝓥 k r δ (cell (2 * m * D.a₀) δ 0) w → ∀ᶠ N in atTop, ‖wordVal D.R D.z i N w‖ ≤ K + 1 := by
  obtain ⟨K, r, hK, hF⟩ := hF 𝓥 k m δ h𝓥 hm hδ
  refine ⟨K, r, hK, ?_⟩
  filter_upwards [hT, hP, hF] with i hT hP hF H hH hs w₀ hw₀
  have hℓ : 0 < 2 * m * D.a₀ := by positivity
  set ℓ := 2 * m * D.a₀ with hℓd
  by_contra hcon
  rw [not_eventually] at hcon
  haveI := frequently_iff_neBot.1 hcon
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of (atTop ⊓ 𝓟 {N | ¬‖wordVal D.R D.z i N w₀‖ ≤ K + 1})
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := (Ultrafilter.of_le _).trans inf_le_left
  have h𝒰' : ∀ᶠ N in (𝒰 : Filter ℕ), ¬‖wordVal D.R D.z i N w₀‖ ≤ K + 1 :=
    ((Ultrafilter.of_le _).trans inf_le_right) (mem_principal_self _)
  let l : Word → ℂ := fun w => limUnder (𝒰 : Filter ℕ) fun N => wordVal D.R D.z i N w
  have conv : ∀ {B w}, B ⊆ grid H → Filled 𝓥 k r δ ℓ δ B w →
      Tendsto (fun N => wordVal D.R D.z i N w) 𝒰 (𝓝 (l w)) := fun hB hw =>
    ultra_lim (h𝒰 ((hF H hs).mono fun N h => h _ (hw.mono hB)))
  have lab : ∀ {B w}, Filled 𝓥 k r δ ℓ δ B w → ∀ p ∈ w, p.1 ∈ 𝓥 := fun hw p hp => by
    obtain ⟨_, _, h, _⟩ := hw.mem hp; exact h
  have chess : Chess D.θ 𝓥 k r H δ ℓ δ K fun w => ‖l w‖ := by
    refine ⟨hK, fun _ => norm_nonneg _, ?_, ?_, ?_, ?_, ?_, fun μ V hV => ⟨hθ μ V hV, hC.theta_theta μ V (h𝓥 V hV)⟩⟩
    · exact le_of_tendsto (conv (B := ∅) (by simp) Filled.nil).norm (Eventually.of_forall fun N => wordVal_nil _ _ _ _)
    · intro B hB w w' hw hp
      have hw' : Filled 𝓥 k r δ ℓ δ B w' := by
        obtain ⟨c, h1, h2⟩ := hw
        exact ⟨c, h1, by rw [← h2]; exact (Multiset.coe_eq_coe.2 hp).symm⟩
      refine tendsto_nhds_unique (conv hB hw).norm ((conv hB hw').norm.congr fun N => ?_)
      exact (hC.perm i N (fun p hp => h𝓥 _ (lab hw p hp)) hp).symm
    · intro B q hB hB' w hw
      have e : (fun μ => ℓ * (q μ : ℝ)) = fun μ => D.a₀ * ((2 * m * q μ : ℤ) : ℝ) := by
        funext μ; rw [hℓd]; push_cast; ring
      have hw' := hw.shift q
      have := hT 𝓥 δ (fun μ => 2 * m * q μ) h𝓥 hδ
      refine congrArg _ (tendsto_nhds_unique (conv hB' hw') ((conv hB hw).congr' (h𝒰 ?_)))
      filter_upwards [this] with N h
      rw [e]
      refine (h w (lab hw) (inside hℓ.le hs hB hw) ?_).symm
      rw [← e]
      exact inside hℓ.le hs hB' hw'
    · intro μ A hA hA' a b ha hb
      have hr : ∀ {a}, Filled 𝓥 k r δ ℓ δ A a → ∀ {b}, Filled 𝓥 k r δ ℓ δ A b →
          Tendsto (fun N => wordVal D.R D.z i N (reflW D.θ μ a ++ b)) 𝒰 (𝓝 (l (reflW D.θ μ a ++ b))) := by
        intro a ha b hb
        refine conv (B := A.image (flipCell μ) ∪ A) (Finset.union_subset (fun n hn => ?_) hA)
          ((ha.refl (hθ μ)).append hb ?_)
        · obtain ⟨n, hm, rfl⟩ := Finset.mem_image.1 hn
          have h1 := hA' n hm
          have h2 := mem_box.1 (hA hm)
          refine mem_box.2 fun ν => ?_
          have := h2 ν
          simp only [flipCell]
          split
          · next e => subst e; push_cast at this ⊢; omega
          · exact this
        · rw [Finset.disjoint_left]
          intro n hn hn'
          obtain ⟨n, hm, rfl⟩ := Finset.mem_image.1 hn
          have h1 := hA' _ hm
          have h2 := hA' _ hn'
          simp only [flipCell, if_true] at h2
          omega
      refine schwarz (v := l (reflW D.θ μ b ++ a)) fun x y => ?_
      have half : ∀ {a}, Filled 𝓥 k r δ ℓ δ A a → (∀ p ∈ a, p.1 ∈ D.G) ∧ Inside tr i δ a ∧
          (∀ p ∈ a, ∀ x ∈ tsupport p.2, δ ≤ x μ) ∧ a.Pairwise (Sep δ) := fun ha =>
        ⟨fun p hp => h𝓥 _ (lab ha p hp), inside hℓ.le hs hA ha, fun p hp x hx => by
          obtain ⟨n, hn, -, hS⟩ := ha.mem hp
          have h1 := (hS hx μ).1
          have h2 : (0 : ℝ) ≤ n μ := by exact_mod_cast hA' n hn
          nlinarith, ha.sep hℓ.le hδ⟩
      have hp := hP μ δ hδ 2 ![a, b] (by
        intro s; fin_cases s
        · exact half ha
        · exact half hb) ![x, y]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hp
      set S := star x * x * l (reflW D.θ μ a ++ a) + star x * y * l (reflW D.θ μ a ++ b) +
        star y * x * l (reflW D.θ μ b ++ a) + star y * y * l (reflW D.θ μ b ++ b) with hS
      have hlim : Tendsto (fun N => star x * x * wordVal D.R D.z i N (reflW D.θ μ a ++ a) +
          star x * y * wordVal D.R D.z i N (reflW D.θ μ a ++ b) +
          (star y * x * wordVal D.R D.z i N (reflW D.θ μ b ++ a) +
          star y * y * wordVal D.R D.z i N (reflW D.θ μ b ++ b))) 𝒰 (𝓝 S) := by
        rw [hS, add_assoc (_ + _)]
        exact (((hr ha ha).const_mul _).add ((hr ha hb).const_mul _)).add
          (((hr hb ha).const_mul _).add ((hr hb hb).const_mul _))
      have hre : ∀ η : ℝ, 0 < η → -η ≤ S.re ∧ |S.im| ≤ η := fun η hη => by
        have hev := h𝒰 (hp η hη)
        refine ⟨ge_of_tendsto ((Complex.continuous_re.tendsto _).comp hlim) ?_,
          le_of_tendsto ((continuous_abs.comp Complex.continuous_im).tendsto _ |>.comp hlim) ?_⟩
        · filter_upwards [hev] with N hN
          obtain ⟨t, ht, hN⟩ := hN
          have := (Complex.abs_re_le_norm _).trans hN
          rw [Complex.sub_re, Complex.ofReal_re, abs_le] at this
          simp only [comp]; linarith [this.1]
        · filter_upwards [hev] with N hN
          obtain ⟨t, ht, hN⟩ := hN
          have := (Complex.abs_im_le_norm _).trans hN
          rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at this
          exact this
      refine ⟨le_of_forall_pos_le_add fun η hη => by linarith [(hre η hη).1], ?_⟩
      exact abs_nonpos_iff.1 (le_of_forall_pos_le_add fun η hη => by simpa using (hre η hη).2)
    · intro w hw
      exact le_of_tendsto (conv subset_rfl hw).norm (h𝒰 ((hF H hs).mono fun N h => h _ hw))
  have h1 := chess.one_cell hH hw₀
  have h0 : ({0} : Finset (Fin 4 → ℤ)) ⊆ grid H := by
    intro n hn
    rw [Finset.mem_singleton.1 hn]
    refine mem_box.2 fun ν => ?_
    push_cast; simp only [Pi.zero_apply]; omega
  have h2 := (conv h0 (Filled.one hw₀)).norm.eventually (gt_mem_nhds (show ‖l w₀‖ < K + 1 by linarith))
  obtain ⟨N, h3, h4⟩ := (h2.and h𝒰').exists
  exact h4 h3.le

open LatticeDag.Compact

/-! ## From the scalar subtraction to the mean value -/

theorem good_list {n : ℕ} [NeZero n] (l : List (Config n → Obs n)) (h : ∀ x ∈ l, x ∈ Compact.Good n) : l.prod ∈ Compact.Good n := by
  induction l with
  | nil => exact good_const 1
  | cons a l ih =>
    rw [List.prod_cons]
    exact good_mul (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

theorem expect_sub {n : ℕ} [NeZero n] (β m : ℝ) {A B : Config n → Obs n} (hA : A ∈ Compact.Good n) (hB : B ∈ Compact.Good n) (c : ℂ) :
    expect β m (A - c • B) = expect β m A - c * expect β m B := by
  rw [sub_eq_add_neg, ← neg_smul, expect_add β m hA ((Compact.Good n).smul_mem _ hB), expect_smul]; ring

/-- Expansion of a product of centered fields. -/
theorem center {n : ℕ} [NeZero n] (β m : ℝ) {A : Mark → Config n → Obs n} (hA : ∀ p, A p ∈ Compact.Good n) (e : Mark → ℂ)
    {K : ℝ} (hK : 0 ≤ K) : ∀ l u : Word, (∀ s, s.Sublist l → ‖expect β m ((u ++ s).map A).prod‖ ≤ K) →
      (∀ p ∈ l, ‖e p‖ ≤ K) →
      ‖expect β m ((u.map A).prod * (l.map fun p => A p - e p • (1 : Config n → Obs n)).prod)‖ ≤ K * (1 + K) ^ l.length := by
  intro l
  induction l with
  | nil =>
    intro u h _
    simpa using h [] (List.Sublist.refl _)
  | cons p t ih =>
    intro u h he
    have h1 := ih (u ++ [p]) (fun s hs => by simpa using h (p :: s) (hs.cons₂ p)) fun q hq => he q (by simp [hq])
    have h2 := ih u (fun s hs => h s (hs.cons p)) fun q hq => he q (by simp [hq])
    set T := (t.map fun p => A p - e p • (1 : Config n → Obs n)).prod with hT
    have gT : T ∈ Compact.Good n := good_list _ fun x hx => by
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
      exact (Compact.Good n).sub_mem (hA q) ((Compact.Good n).smul_mem _ (good_const 1))
    have gu : ∀ v : Word, (v.map A).prod ∈ Compact.Good n := fun v => good_list _ fun x hx => by
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx; exact hA q
    have e1 : (u.map A).prod * ((p :: t).map fun p => A p - e p • (1 : Config n → Obs n)).prod =
        ((u ++ [p]).map A).prod * T - e p • ((u.map A).prod * T) := by
      rw [List.map_cons, List.prod_cons, ← hT, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, sub_mul, mul_sub, smul_mul_assoc, one_mul, mul_smul_comm, mul_assoc]
    rw [e1, expect_sub β m (good_mul (gu _) gT) (good_mul (gu _) gT)]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, List.length_cons, pow_succ]
    have h3 : ‖e p‖ * ‖expect β m ((u.map A).prod * T)‖ ≤ K * (K * (1 + K) ^ t.length) :=
      mul_le_mul (he p (by simp)) h2 (norm_nonneg _) hK
    calc _ ≤ K * (1 + K) ^ t.length + K * (K * (1 + K) ^ t.length) := add_le_add h1 h3
      _ = _ := by ring

/-- The word of a tuple. -/
def word {k : ℕ} (V : Fin k → Label) (f : Fin k → Test) : Word := List.ofFn fun j => (V j, f j)

theorem list_eval {n : ℕ} (l : Word) (F : Mark → Config n → Obs n) (U : Config n) :
    (l.map F).prod U = (l.map fun p => F p U).prod := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- Bounds on the words bound the correlation function. -/
theorem corr_le (R : Renormalization tr) (z : ℕ → ℕ → Label → Test → ℂ) (i N : ℕ) {k : ℕ} (V : Fin k → Label)
    (f : Fin k → Test) {K : ℝ} (hK : 0 ≤ K) (h : ∀ s : Word, s.Sublist (word V f) → ‖wordVal R z i N s‖ ≤ K) :
    ‖R.corr i N V f‖ ≤ K * (1 + K) ^ k := by
  by_cases hv : vac tr i N = 0
  · have : R.corr i N V f = 0 := by
      unfold Renormalization.corr expect
      rw [show denominator (n := tr.size i N) (tr.β i N) (tr.m i N) = 0 from hv, div_zero]
    rw [this, norm_zero]; positivity
  let A : Mark → Config (tr.size i N) → Obs (tr.size i N) := fun p => R.smear i N p.1 p.2 - z i N p.1 p.2 • 1
  have hA : ∀ p, A p ∈ Compact.Good _ := fun p =>
    (Compact.Good _).sub_mem (good_smear R i N _ _) ((Compact.Good _).smul_mem _ (good_const 1))
  let μ : Mark → ℂ := fun p => expect (tr.β i N) (tr.m i N) (R.smear i N p.1 p.2)
  have hw : ∀ w, wordVal R z i N w = expect (tr.β i N) (tr.m i N) (w.map A).prod := fun w => by
    unfold wordVal
    congr 1
    funext U
    rw [list_eval]
    simp only [wordObs, A, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, Algebra.algebraMap_eq_smul_one]
  have h1 : expect (tr.β i N) (tr.m i N) (1 : Config (tr.size i N) → Obs (tr.size i N)) = 1 := by
    have : wordVal R z i N [] = vac tr i N / vac tr i N := by
      unfold wordVal expect wordObs vac
      simp only [List.map_nil, List.prod_nil, berezin_one]
      rfl
    rw [div_self hv, hw] at this
    simpa using this
  have he : ∀ p, μ p - z i N p.1 p.2 = wordVal R z i N [p] := fun p => by
    rw [hw, List.map_singleton, List.prod_singleton]
    refine ((expect_sub (tr.β i N) (tr.m i N) (good_smear R i N p.1 p.2) (good_const 1) (z i N p.1 p.2)).trans ?_).symm
    refine (congrArg (fun t => expect (tr.β i N) (tr.m i N) (R.smear i N p.1 p.2) - z i N p.1 p.2 * t) h1).trans ?_
    rw [mul_one]
  have hc : R.corr i N V f = expect (tr.β i N) (tr.m i N)
      ((([] : Word).map A).prod * ((word V f).map fun p => A p - (μ p - z i N p.1 p.2) • 1).prod) := by
    unfold Renormalization.corr
    congr 1
    funext U
    rw [List.map_nil, List.prod_nil, one_mul, list_eval, word, List.map_ofFn]
    congr 2
    funext j
    simp only [Renormalization.field, comp, A, μ, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, Algebra.algebraMap_eq_smul_one,
      sub_smul]
    abel
  rw [hc]
  have := center (tr.β i N) (tr.m i N) hA (fun p => μ p - z i N p.1 p.2) hK (word V f) []
    (fun s hs => by rw [List.nil_append, ← hw]; exact h s hs)
    (fun p hp => by beta_reduce; rw [he]; exact h _ (List.singleton_sublist.2 hp))
  simpa [word] using this

/-! ## Scaling of the test functions -/

theorem corr_scale (R : Renormalization tr) (i N : ℕ) {k : ℕ} (V : Fin k → Label) (c : Fin k → ℂ) (g : Fin k → Test) :
    R.corr i N V (fun j => c j • g j) = (∏ j, c j) * R.corr i N V g := by
  simp only [corr_eq, field_smul_right, ev]
  rw [MultilinearMap.map_smul_univ, expect_smul]

/-- The seminorms of `UnitWord`. -/
def norms (r : ℕ) : Finset (ℕ × ℕ) := {0} ×ˢ Finset.range (r + 1)

theorem le_norms {r j : ℕ} (hj : j ≤ r) (f : Test) :
    SchwartzMap.seminorm ℂ 0 j f ≤ (norms r).sup (schwartzSeminormFamily ℂ E4 ℂ) f := by
  have : (0, j) ∈ norms r := by simp [norms]; omega
  exact Finset.le_sup (f := schwartzSeminormFamily ℂ E4 ℂ) this f

theorem prod_eps {k : ℕ} (a : Fin k → ℝ) (C : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ C * ∏ j, (a j + δ) ≤ C * ∏ j, a j + η := by
  have hc : Continuous fun δ : ℝ => C * ∏ j, (a j + δ) := by fun_prop
  have h := (hc.tendsto 0).eventually (gt_mem_nhds (show C * ∏ j, (a j + 0) < C * ∏ j, a j + η by simpa using hη))
  obtain ⟨δ, h1, h2⟩ := (h.filter_mono nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
  exact ⟨δ, h2, h1.le⟩

/-- Every admissible tuple is a multiple of a tuple of unit size. -/
theorem to_unit {k : ℕ} {ρ ε : ℝ} (r : ℕ) {f : Fin k → Test} (hf : Adm ρ ε f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : Fin k → Test, Adm ρ ε g ∧ (∀ j, ∀ q ≤ r, SchwartzMap.seminorm ℂ 0 q (g j) ≤ 1) ∧
      ∀ (R : Renormalization tr) i N V, ‖R.corr i N V f‖ =
        (∏ j, ((norms r).sup (schwartzSeminormFamily ℂ E4 ℂ) (f j) + δ)) * ‖R.corr i N V g‖ := by
  set t : Fin k → ℝ := fun j => (norms r).sup (schwartzSeminormFamily ℂ E4 ℂ) (f j) + δ with ht
  have h0 : ∀ j, 0 < t j := fun j => by have := apply_nonneg ((norms r).sup (schwartzSeminormFamily ℂ E4 ℂ)) (f j); simp only [t]; linarith
  have hs : ∀ j, tsupport (((t j)⁻¹ : ℂ) • f j) ⊆ tsupport (f j) := fun j =>
    closure_mono fun x hx h => hx (by simp [h])
  refine ⟨fun j => ((t j)⁻¹ : ℂ) • f j, ⟨fun j => (hs j).trans (hf.1 j), fun j j' hj x hx y hy =>
    hf.2 j j' hj x (hs j hx) y (hs j' hy)⟩, fun j q hq => ?_, fun R i N V => ?_⟩
  · rw [map_smul_eq_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (h0 j).le, inv_mul_le_one₀ (h0 j)]
    exact (le_norms hq _).trans (by simp only [t]; linarith)
  · have : f = fun j => (t j : ℂ) • (((t j)⁻¹ : ℂ) • f j) := by
      funext j
      rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast (h0 j).ne'), one_smul]
    conv_lhs => rw [this]
    rw [corr_scale, norm_mul, norm_prod]
    congr 1
    exact Finset.prod_congr rfl fun j _ => by rw [Complex.norm_real, Real.norm_of_nonneg (h0 j).le]

/-! ## The bounds for words with labels in `G` -/

theorem UnitWord.weaken {𝓥 : Finset Label} {k r r' : ℕ} {ε ε' : ℝ} {S S' : Set E4} {w : Word}
    (h : UnitWord 𝓥 k r ε S w) (hr : r' ≤ r) (hε : ε' ≤ ε) (hS : S ⊆ S') : UnitWord 𝓥 k r' ε' S' w :=
  { h.mono hr hS with sep := h.sep.imp fun hpq x hx y hy => hε.trans (hpq x hx y hy) }

/-- Bounds on all words near the origin: at a fixed word one constant for all periods, and uniform in the
words a constant for each period. -/
theorem word_bounds {R : Renormalization tr} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes tr} (hG : Grid D)
    (hC : Conventions D) (hT : GridTranslation D) (hP : ReflectionPositive D) (hF : FilledCells D)
    (hM : MassComparison R z D) (𝓥 : Finset Label) (h𝓥 : ∀ V ∈ 𝓥, V ∈ D.G) (hθ : ∀ μ, ∀ V ∈ 𝓥, D.θ μ V ∈ 𝓥)
    (k : ℕ) (ρ ε : ℝ) (hε : 0 < ε) : ∃ (K : ℝ) (r : ℕ), 0 ≤ K ∧ ∀ᶠ i in atTop,
      (∀ w, UnitWord 𝓥 k r ε (Metric.closedBall 0 ρ) w → ∀ᶠ N in atTop, ‖wordVal R z i N w‖ ≤ K) ∧
      ∃ K' : ℝ, 0 ≤ K' ∧ ∀ᶠ N in atTop, ∀ w, UnitWord 𝓥 k r ε (Metric.closedBall 0 ρ) w →
        ‖wordVal R z i N w‖ ≤ K' := by
  obtain ⟨m, hm, hcells⟩ := hG.cells (max ρ 0 + 1)
  have ha := hG.pos
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; have := le_max_right ρ 0; simp at hm; linarith
    · exact h
  have hρ : ρ + 1 < m * D.a₀ := lt_of_le_of_lt (by linarith [le_max_left ρ 0]) hm
  set δ := min ε 1 with hδd
  have hδ : 0 < δ := lt_min hε one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  obtain ⟨K, r, hK, h1⟩ := cell_limit ha hC hT hP hF 𝓥 k m δ h𝓥 hθ hm0 hδ
  obtain ⟨K₂, r₂, hK₂, h2⟩ := hF 𝓥 k m δ h𝓥 hm0 hδ
  obtain ⟨r₃, h3⟩ := hM 𝓥 k ρ ε h𝓥 hε
  refine ⟨K + 1 + 1, max r (max r₂ r₃), by linarith, ?_⟩
  filter_upwards [hcells, h1, h2, h3, hT, tr.side_lim.eventually_gt_atTop 0] with i hi h1 h2 h3 hT hpos
  obtain ⟨H, hH⟩ := hi
  have hH1 : 1 ≤ H := by
    rcases Nat.eq_zero_or_pos H with h | h
    · subst h; rw [hH] at hpos; simp at hpos
    · exact h
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH1
  have hbig : 2 * (m * D.a₀) ≤ tr.side i / 2 := by rw [hH]; nlinarith [mul_pos (show (0 : ℝ) < m by exact_mod_cast hm0) ha]
  let v : E4 := (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun μ => D.a₀ * ((fun _ => (m : ℤ) : Fin 4 → ℤ) μ : ℝ)
  have hv : ∀ μ, v μ = m * D.a₀ := fun μ => by simp [v, mul_comm]
  have hball : ∀ x : E4, x ∈ Metric.closedBall (0 : E4) ρ → ∀ μ, |x μ| ≤ ρ := fun x hx μ => by
    have := PiLp.norm_apply_le x μ
    rw [Real.norm_eq_abs] at this
    exact this.trans (by simpa using hx)
  -- the word is moved into the cell 0
  have move : ∀ {r' w}, UnitWord 𝓥 k r' ε (Metric.closedBall 0 ρ) w →
      UnitWord 𝓥 k r' δ (cell (2 * m * D.a₀) δ 0) (w.map (shiftM v)) := fun {r' w} hw =>
    (hw.weaken le_rfl (min_le_left _ _) subset_rfl).shift v fun x hx μ => by
      have := abs_le.1 (hball _ hx μ)
      rw [PiLp.sub_apply, hv] at this
      simp only [Pi.zero_apply, Int.cast_zero]
      constructor <;> linarith [this.1, this.2]
  have htr := hT 𝓥 δ (fun _ => m) h𝓥 hδ
  have same : ∀ᶠ N in atTop, ∀ {r' w}, UnitWord 𝓥 k r' ε (Metric.closedBall 0 ρ) w →
      wordVal D.R D.z i N (w.map (shiftM v)) = wordVal D.R D.z i N w := by
    filter_upwards [htr] with N h r' w hw
    refine h w hw.label (fun p hp x hx μ => ?_) fun p hp x hx μ => ?_
    · have := hball x (hw.supp p hp hx) μ
      linarith
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      have := abs_le.1 (hball _ (hw.supp q hq (shiftT_supp hx)) μ)
      rw [PiLp.sub_apply, show ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun μ => D.a₀ * ((fun _ => (m : ℤ) : Fin 4 → ℤ) μ : ℝ)) μ
        = m * D.a₀ from hv μ] at this
      rw [abs_le]
      constructor <;> linarith [this.1, this.2]
  have h3 := h3 1 one_pos
  constructor
  · intro w hw
    have hw1 := hw.weaken (le_max_left _ _) le_rfl subset_rfl
    have hw3 := hw.weaken ((le_max_right _ _).trans (le_max_right _ _)) le_rfl subset_rfl
    filter_upwards [h1 H hH1 hH _ (move hw1), same, h3] with N g1 g2 g3
    rw [g2 hw1] at g1
    have := norm_add_le (wordVal R z i N w - wordVal D.R D.z i N w) (wordVal D.R D.z i N w)
    rw [sub_add_cancel] at this
    linarith [g3 w hw3]
  · refine ⟨K₂ ^ (2 * H) ^ 4 + 1, by positivity, ?_⟩
    filter_upwards [h2 H hH, same, h3] with N g1 g2 g3 w hw
    have hw2 := hw.weaken ((le_max_left _ _).trans (le_max_right _ _)) le_rfl subset_rfl
    have hw3 := hw.weaken ((le_max_right _ _).trans (le_max_right _ _)) le_rfl subset_rfl
    have h0 : ({0} : Finset (Fin 4 → ℤ)) ⊆ grid H := by
      intro n hn
      rw [Finset.mem_singleton.1 hn]
      refine mem_box.2 fun ν => ?_
      push_cast; simp only [Pi.zero_apply]; omega
    have g1 := g1 _ ((Filled.one (move hw2)).mono h0)
    rw [g2 hw2] at g1
    have := norm_add_le (wordVal R z i N w - wordVal D.R D.z i N w) (wordVal D.R D.z i N w)
    rw [sub_add_cancel] at this
    linarith [g3 w hw3]

theorem word_unit {𝓥 : Finset Label} {k r : ℕ} {ρ ε : ℝ} {V : Fin k → Label} (hV : ∀ j, V j ∈ 𝓥) {g : Fin k → Test}
    (hg : Adm ρ ε g) (h1 : ∀ j, ∀ q ≤ r, SchwartzMap.seminorm ℂ 0 q (g j) ≤ 1) :
    UnitWord 𝓥 k r ε (Metric.closedBall 0 ρ) (word V g) where
  len := by simp [word]
  label p hp := by obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hp; exact hV j
  supp p hp := by obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hp; exact hg.1 j
  norm p hp := by obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hp; exact h1 j
  sep := by
    unfold word
    rw [List.pairwise_ofFn]
    intro j j' hj x hx y hy
    have := hg.2 j j' hj x hx y hy
    refine le_trans ?_ (PiLp.norm_apply_le (x - y) 0)
    rw [PiLp.sub_apply, Real.norm_eq_abs, le_abs]
    right; linarith

/-- Both bounds for one list of labels, in a form that is linear in the labels. -/
def Both (R : Renormalization tr) {k : ℕ} (V : Fin k → Label) : Prop :=
  ∀ ρ ε : ℝ, 0 < ε → ∃ (A : ℝ) (s : Finset (ℕ × ℕ)), 0 ≤ A ∧ ∀ᶠ i in atTop,
    (∀ f, Adm ρ ε f → ∀ η : ℝ, 0 < η → ∀ᶠ N in atTop, ‖R.corr i N V f‖ ≤ A * semi s f + η) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop, ∀ f, Adm ρ ε f → ‖R.corr i N V f‖ ≤ C * semi s f

theorem semi_mono {k : ℕ} {s s' : Finset (ℕ × ℕ)} (h : s ⊆ s') (f : Fin k → Test) : semi s f ≤ semi s' f :=
  Finset.prod_le_prod (fun _ _ => apply_nonneg _ _) fun j _ => Finset.sup_mono (f := schwartzSeminormFamily ℂ E4 ℂ) h (f j)

theorem semi_nonneg {k : ℕ} (s : Finset (ℕ × ℕ)) (f : Fin k → Test) : 0 ≤ semi s f :=
  Finset.prod_nonneg fun _ _ => apply_nonneg _ _

theorem both_G {R : Renormalization tr} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes tr} (hG : Grid D)
    (hC : Conventions D) (hT : GridTranslation D) (hP : ReflectionPositive D) (hF : FilledCells D)
    (hM : MassComparison R z D) {k : ℕ} (V : Fin k → Label) (hV : ∀ j, V j ∈ D.G) : Both R V := by
  classical
  intro ρ ε hε
  choose 𝓦 h1 h2 h3 using fun j => hC.orbit (V j) (hV j)
  let 𝓥 := Finset.univ.biUnion 𝓦
  have hV𝓥 : ∀ j, V j ∈ 𝓥 := fun j => Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, h1 j⟩
  obtain ⟨K, r, hK, h⟩ := word_bounds hG hC hT hP hF hM 𝓥
    (fun W hW => by obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 hW; exact h2 j W hj)
    (fun μ W hW => by
      obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 hW
      exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, h3 j μ W hj⟩) k ρ ε hε
  refine ⟨K * (1 + K) ^ k, norms r, by positivity, ?_⟩
  filter_upwards [h] with i hi
  obtain ⟨hp, K', hK', hu⟩ := hi
  constructor
  · intro f hf η hη
    obtain ⟨δ, hδ, hle⟩ := prod_eps (fun j => (norms r).sup (schwartzSeminormFamily ℂ E4 ℂ) (f j)) (K * (1 + K) ^ k) hη
    obtain ⟨g, hg, hg1, hc⟩ := to_unit (tr := tr) r hf hδ
    have hw := word_unit hV𝓥 hg hg1
    have : ∀ᶠ N in atTop, ∀ s ∈ (word V g).sublists.toFinset, ‖wordVal R z i N s‖ ≤ K :=
      (Finset.eventually_all _).2 fun s hs => hp s (hw.sublist (List.mem_sublists.1 (List.mem_toFinset.1 hs)))
    filter_upwards [this] with N hN
    have := corr_le R z i N V g hK fun s hs => hN s (List.mem_toFinset.2 (List.mem_sublists.2 hs))
    rw [hc]
    refine le_trans ?_ hle
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right this (Finset.prod_nonneg fun j _ => add_nonneg (apply_nonneg _ _) hδ.le)
  · refine ⟨K' * (1 + K') ^ k, by positivity, ?_⟩
    filter_upwards [hu] with N hN f hf
    refine le_of_forall_pos_le_add fun η hη => ?_
    obtain ⟨δ, hδ, hle⟩ := prod_eps (fun j => (norms r).sup (schwartzSeminormFamily ℂ E4 ℂ) (f j)) (K' * (1 + K') ^ k) hη
    obtain ⟨g, hg, hg1, hc⟩ := to_unit (tr := tr) r hf hδ
    have hw := word_unit hV𝓥 hg hg1
    have := corr_le R z i N V g hK' fun s hs => hN s (hw.sublist hs)
    rw [hc]
    refine le_trans ?_ hle
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right this (Finset.prod_nonneg fun j _ => add_nonneg (apply_nonneg _ _) hδ.le)

theorem both_all {R : Renormalization tr} {G : Set Label} (hG : Submodule.span ℂ G = ⊤) {k : ℕ}
    (h : ∀ V : Fin k → Label, (∀ j, V j ∈ G) → Both R V) : ∀ V : Fin k → Label, Both R V := by
  classical
  refine multi_ind _ G hG h ?_ ?_ ?_
  · intro V a ρ ε _
    have : ∀ i N f, R.corr i N (update V a 0) f = 0 := fun i N f => by
      have := corr_smul_left R i N V f a 0 0
      rwa [zero_mul, smul_zero] at this
    refine ⟨0, ∅, le_rfl, Eventually.of_forall fun i => ⟨fun f _ η hη => Eventually.of_forall fun N => ?_,
      0, le_rfl, Eventually.of_forall fun N f _ => ?_⟩⟩
    · rw [this, norm_zero]; linarith
    · rw [this, norm_zero, zero_mul]
  · intro V a x y hx hy ρ ε hε
    obtain ⟨A, s, hA, hx⟩ := hx ρ ε hε
    obtain ⟨A', s', hA', hy⟩ := hy ρ ε hε
    refine ⟨A + A', s ∪ s', add_nonneg hA hA', ?_⟩
    filter_upwards [hx, hy] with i hx hy
    obtain ⟨hx, C, hC, hx'⟩ := hx
    obtain ⟨hy, C', hC', hy'⟩ := hy
    have m1 := fun f : Fin k → Test => semi_mono (Finset.subset_union_left (s₁ := s) (s₂ := s')) f
    have m2 := fun f : Fin k → Test => semi_mono (Finset.subset_union_right (s₁ := s) (s₂ := s')) f
    refine ⟨fun f hf η hη => ?_, C + C', add_nonneg hC hC', ?_⟩
    · filter_upwards [hx f hf (η / 2) (by positivity), hy f hf (η / 2) (by positivity)] with N h1 h2
      rw [corr_add_left]
      refine (norm_add_le _ _).trans ?_
      linarith [mul_le_mul_of_nonneg_left (m1 f) hA, mul_le_mul_of_nonneg_left (m2 f) hA']
    · filter_upwards [hx', hy'] with N h1 h2 f hf
      rw [corr_add_left]
      refine (norm_add_le _ _).trans ?_
      linarith [h1 f hf, h2 f hf, mul_le_mul_of_nonneg_left (m1 f) hC, mul_le_mul_of_nonneg_left (m2 f) hC']
  · intro V a c x hx ρ ε hε
    obtain ⟨A, s, hA, hx⟩ := hx ρ ε hε
    refine ⟨‖c‖ * A, s, by positivity, ?_⟩
    filter_upwards [hx] with i hx
    obtain ⟨hx, C, hC, hx'⟩ := hx
    refine ⟨fun f hf η hη => ?_, ‖c‖ * C, by positivity, ?_⟩
    · filter_upwards [hx f hf (η / (‖c‖ + 1)) (by positivity)] with N h1
      rw [corr_smul_left, norm_mul]
      have h2 : ‖c‖ * (η / (‖c‖ + 1)) ≤ η := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg c]
      nlinarith [mul_le_mul_of_nonneg_left h1 (norm_nonneg c)]
    · filter_upwards [hx'] with N h1 f hf
      rw [corr_smul_left, norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (h1 f hf) (norm_nonneg c)

/-- **The two bounds from the leaves.** -/
theorem bounds_of_leaves {R : Renormalization tr} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes tr} (hG : Grid D)
    (hC : Conventions D) (hT : GridTranslation D) (hP : ReflectionPositive D) (hF : FilledCells D)
    (hM : MassComparison R z D) : FixedPeriodBound R ∧ LimitBound R := by
  have h : ∀ (k : ℕ) (V : Fin k → Label), Both R V := fun k =>
    both_all hC.span fun V hV => both_G hG hC hT hP hF hM V hV
  constructor
  · intro k V ρ ε hε
    obtain ⟨_, s, _, h⟩ := h k V ρ ε hε
    exact h.mono fun i hi => let ⟨_, C, _, hC⟩ := hi; ⟨C, s, hC⟩
  · intro k V ρ ε hε
    obtain ⟨A, s, _, h⟩ := h k V ρ ε hε
    refine ⟨A, s, h.mono fun i hi c hc F hF f hf => le_of_forall_pos_le_add fun η hη => ?_⟩
    exact le_of_tendsto (hF f hf).norm (hc.tendsto_atTop.eventually (hi.1 f hf η hη))

/-- If the mass is exactly 0 and the fields are those of the notes, there is nothing to compare. -/
theorem massComparison_zero (D : Notes tr) : MassComparison (tr := massless tr) D.R D.z
    ⟨D.R, D.z, D.G, D.θ, D.a₀⟩ := fun _ _ _ _ _ _ => ⟨0, Eventually.of_forall fun _ η hη =>
      Eventually.of_forall fun _ _ _ => by simpa using hη.le⟩

/-- The leaves for one renormalization `R` of a trajectory. -/
structure Leaves (R : Renormalization tr) (z : ℕ → ℕ → Label → Test → ℂ) (D : Notes tr) : Prop where
  grid : Grid D
  conventions : Conventions D
  translation : GridTranslation D
  reflection : ReflectionPositive D
  filled : FilledCells D
  mass : MassComparison R z D

/-- **The first bound from the leaves.** -/
theorem fixedPeriodBound_of_leaves {R : Renormalization tr} {z D} (h : Leaves R z D) : FixedPeriodBound R :=
  (bounds_of_leaves h.grid h.conventions h.translation h.reflection h.filled h.mass).1

/-- **The second bound from the leaves.** -/
theorem limitBound_of_leaves {R : Renormalization tr} {z D} (h : Leaves R z D) : LimitBound R :=
  (bounds_of_leaves h.grid h.conventions h.translation h.reflection h.filled h.mass).2

/-- The leaves give a limit theory. This replaces `UniformBounds` and `Compactness` in the root. -/
theorem selection_of_leaves {R : Renormalization tr} {z D} (h : Leaves R z D) : Nonempty (Selection R) :=
  selection_of_bounds R (fixedPeriodBound_of_leaves h) (limitBound_of_leaves h)

end LatticeDag.BoundsSplit
