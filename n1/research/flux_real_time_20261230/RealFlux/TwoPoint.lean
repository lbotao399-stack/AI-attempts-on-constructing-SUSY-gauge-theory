import LatticeDag.FieldNodes
import LatticeGap.Checks.Tube
import RealFlux.Turn

/-! # The two-point function

The function in the tube, its translations, the exchange of two odd labels, and the continuation to the strip `|Re z| < |x|` by the
quarter turn. -/

noncomputable section

open scoped Topology ContDiff
open MeasureTheory Filter Set Function Complex Matrix GoT LatticeGap LatticeDag.FieldNodes

namespace RealFlux

variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture}

/-- The first point is the origin, the second has the complex time `z` and the space part `v`. -/
def cp (z : ℂ) (v : Fin 3 → ℂ) : Fin 2 → Fin 4 → ℂ := ![0, Fin.cons z v]

theorem cp_mem {z : ℂ} {v : Fin 3 → ℂ} (h : 0 < z.im) (h' : ∑ s, (v s).im ^ 2 < z.im ^ 2) : cp z v ∈ tube 2 := by
  intro i j e
  obtain rfl : i = 0 := by omega
  obtain rfl : j = 1 := by omega
  simpa [cp] using ⟨h, h'⟩

theorem cp_real {z : ℂ} (x : X3) (h : 0 < z.im) : cp z (fun k => (x k : ℂ)) ∈ tube 2 := cp_mem h (by simpa using pow_pos h 2)

theorem cp_continuous {Y : Type*} [TopologicalSpace Y] {a : Y → ℂ} {b : Y → Fin 3 → ℂ} (ha : Continuous a) (hb : ∀ k, Continuous fun y => b y k) :
    Continuous fun y => cp (a y) (b y) := by
  refine continuous_pi fun j => continuous_pi fun μ => ?_
  fin_cases j
  · exact continuous_const
  · refine Fin.cases ?_ (fun k => ?_) μ
    · simpa [cp] using ha
    · simpa [cp] using hb k

theorem cp_differentiable {a : ℂ → ℂ} {b : ℂ → Fin 3 → ℂ} (ha : Differentiable ℂ a) (hb : ∀ k, Differentiable ℂ fun y => b y k) :
    Differentiable ℂ fun y => cp (a y) (b y) := by
  refine differentiable_pi.2 fun j => differentiable_pi.2 fun μ => ?_
  fin_cases j
  · exact differentiable_const _
  · refine Fin.cases ?_ (fun k => ?_) μ
    · simpa [cp] using ha
    · simpa [cp] using hb k

/-- `P` at the origin and `Q` at the point `p`. -/
def gg (G : Points) (P Q : Label) (p : Pt) : ℂ := G 2 ![0, e4 p] ![P, Q]

theorem inj2 {a b : E4} (h : a ≠ b) : Injective (![a, b] : Fin 2 → E4) := by
  intro i j e
  fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

theorem inj_e4 {p : Pt} (hp : p ≠ 0) : Injective (![0, e4 p] : Fin 2 → E4) := inj2 (e4_ne hp).symm

/-- On the imaginary axis the function in the tube is the Euclidean one. -/
theorem axis (hB : Built S G o M) (P Q : Label) {s : ℝ} (hs : 0 < s) (x : X3) :
    M.W 2 ![P, Q] (cp (s * I) fun k => (x k : ℂ)) = gg G P Q (s, x) := by
  rw [gg, ← hB.value 2 ![P, Q] ![0, e4 (s, x)] fun i j h => by
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := by omega
    simpa using hs]
  congr 1
  funext j μ
  fin_cases j
  · simp [cp, euclid]
  · refine Fin.cases ?_ (fun k => ?_) μ
    · simp [cp, euclid]
    · simp [cp, euclid, Fin.succ_ne_zero]

theorem differentiable_tube (hB : Built S G o M) (P Q : Label) : DifferentiableOn ℂ (M.W 2 ![P, Q]) (tube 2) := (hB.continues 2 ![P, Q]).1

theorem shift_point (ht : TranslationClause G) (P Q : Label) {p q : Pt} (h : p ≠ q) : G 2 ![e4 p, e4 q] ![P, Q] = gg G P Q (q - p) := by
  have e : (fun j => (![0, e4 (q - p)] : Fin 2 → E4) j + e4 p) = ![e4 p, e4 q] := by
    funext j; fin_cases j
    · simp
    · simp only [Fin.mk_one, cons_val_one, cons_val_zero, ← e4_add, sub_add_cancel]
  rw [gg, ← ht 2 (e4 p) ![0, e4 (q - p)] ![P, Q] (inj_e4 (sub_ne_zero.2 h.symm)), e]

/-- With a regulator the function depends on the difference of the two real points. -/
theorem difference (hA : Axioms S G o) (hB : Built S G o M) (P Q : Label) (p q : Pt) {e : ℝ} (he : 0 < e) :
    M.W 2 ![P, Q] (fun j μ => (((![e4 p, e4 q] : Fin 2 → E4) j μ : ℝ) : ℂ) + if μ = 0 then ((e * j.val : ℝ) : ℂ) * I else 0) =
      M.W 2 ![P, Q] (cp (((q.1 - p.1 : ℝ) : ℂ) + e * I) fun k => ((q.2 k - p.2 k : ℝ) : ℂ)) := by
  let U : Set ℂ := {l | 0 < l.im * (q.1 - p.1) + e}
  have oU : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  have cU : Convex ℝ U := by
    intro a ha b hb s t hs ht st
    have ha : 0 < a.im * (q.1 - p.1) + e := ha
    have hb : 0 < b.im * (q.1 - p.1) + e := hb
    show 0 < (s • a + t • b).im * (q.1 - p.1) + e
    have : (s • a + t • b).im * (q.1 - p.1) + e = s * (a.im * (q.1 - p.1) + e) + t * (b.im * (q.1 - p.1) + e) := by
      simp only [add_im, smul_im, smul_eq_mul]; linear_combination (-e) * st
    rw [this]
    rcases hs.eq_or_lt with rfl | s0
    · have : t = 1 := by linarith
      subst this; linarith
    · have := mul_pos s0 ha
      have := mul_nonneg ht hb.le
      linarith
  let Z : ℂ → Fin 2 → Fin 4 → ℂ := fun l => ![Fin.cons (l * p.1) fun k => (p.2 k : ℂ), Fin.cons (l * q.1 + e * I) fun k => (q.2 k : ℂ)]
  let Y : ℂ → Fin 2 → Fin 4 → ℂ := fun l => cp (l * ((q.1 - p.1 : ℝ) : ℂ) + e * I) fun k => ((q.2 k - p.2 k : ℝ) : ℂ)
  have dZ : Differentiable ℂ Z := by
    refine differentiable_pi.2 fun j => differentiable_pi.2 fun μ => ?_
    fin_cases j <;> refine Fin.cases ?_ (fun k => ?_) μ <;> simp [Z]
  have dY : Differentiable ℂ Y := cp_differentiable (by fun_prop) fun k => differentiable_const _
  have mZ : ∀ l ∈ U, Z l ∈ tube 2 := fun l hl i j h => by
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := by omega
    have hl : 0 < l.im * (q.1 - p.1) + e := hl
    have : 0 < l.im * q.1 + e - l.im * p.1 := by linarith
    simpa [Z] using ⟨by linarith, pow_pos this 2⟩
  have mY : ∀ l ∈ U, Y l ∈ tube 2 := fun l hl => cp_mem (by simpa using hl) (by
    have hl : 0 < l.im * (q.1 - p.1) + e := hl
    simpa using pow_pos hl 2)
  have eq : EqOn (fun l => M.W 2 ![P, Q] (Z l)) (fun l => M.W 2 ![P, Q] (Y l)) U := by
    refine eq_of_axis oU cU.isPreconnected ((differentiable_tube hB P Q).comp dZ.differentiableOn mZ)
      ((differentiable_tube hB P Q).comp dY.differentiableOn mY) (s₀ := 0) (by simpa [U] using he) ?_
    have ev : ∀ᶠ s : ℝ in 𝓝 0, 0 < s * (q.1 - p.1) + e :=
      (Continuous.tendsto (f := fun s : ℝ => s * (q.1 - p.1) + e) (by fun_prop) 0).eventually (lt_mem_nhds (by simpa using he))
    filter_upwards [ev] with s hs
    have ne : ((s * p.1, p.2) : Pt) ≠ (s * q.1 + e, q.2) := fun h => by
      have := congrArg Prod.fst h
      simp only at this
      linarith
    have a1 : Z (s * I) = euclid ![e4 (s * p.1, p.2), e4 (s * q.1 + e, q.2)] := by
      funext j μ
      fin_cases j <;> refine Fin.cases ?_ (fun k => ?_) μ <;> simp [Z, euclid, Fin.succ_ne_zero] <;> ring_nf
    have a2 : Y (s * I) = cp (((s * (q.1 - p.1) + e : ℝ) : ℂ) * I) fun k => (((q.2 - p.2) k : ℝ) : ℂ) := by
      simp only [Y, Pi.sub_apply]; push_cast; ring_nf
    show M.W 2 ![P, Q] (Z (s * I)) = M.W 2 ![P, Q] (Y (s * I))
    rw [a1, a2, axis hB P Q hs, hB.value 2 ![P, Q] _ fun i j h => ?_, shift_point hA.trans P Q ne]
    · exact congrArg _ (Prod.ext (by simp; ring) rfl)
    · obtain rfl : i = 0 := by omega
      obtain rfl : j = 1 := by omega
      simp only [cons_val_zero, cons_val_one, e4_zero]
      linarith
  have := eq (show (1 : ℂ) ∈ U by simpa [U] using he)
  simp only [Y, one_mul] at this
  rw [← this]
  congr 1
  funext j μ
  fin_cases j <;> refine Fin.cases ?_ (fun k => ?_) μ <;> simp [Z, Fin.succ_ne_zero]

/-! ## Exchange -/

/-- Odd up to a null label. -/
def OddUp (G : Points) (o : Ops) (V : Label) : Prop := o.par V + V ∈ null G

theorem par_par (o : Ops) (V : Label) : o.par (o.par V) = V := by
  have : o.par * o.par = 1 := by
    unfold Ops.par
    rw [← map_mul, show ((-1, -1) : SL2 × SL2) * (-1, -1) = 1 by ext <;> simp, map_one]
  exact congrArg (fun T : Module.End ℂ Label => T V) this

/-- The odd part of a label. -/
def oddPart (o : Ops) (V : Label) : Label := (1 / 2 : ℂ) • (V - o.par V)

theorem oddPart_par (o : Ops) (V : Label) : o.par (oddPart o V) = -oddPart o V := by
  rw [oddPart, map_smul, map_sub, par_par, ← smul_neg, neg_sub]

theorem oddPart_null {V : Label} (h : OddUp G o V) : V - oddPart o V ∈ null G := by
  have : V - oddPart o V = (1 / 2 : ℂ) • (o.par V + V) := by
    unfold oddPart; module
  rw [this]; exact (null G).smul_mem _ h

theorem null_pair {x : Fin 2 → E4} (hx : Injective x) {P P' Q Q' : Label} (h : P - P' ∈ null G) (h' : Q - Q' ∈ null G) :
    G 2 x ![P, Q] = G 2 x ![P', Q'] := by
  have u0 : ∀ a b c : Label, update (![a, b] : Fin 2 → Label) 0 c = ![c, b] := fun a b c => by funext j; fin_cases j <;> rfl
  have u1 : ∀ a b c : Label, update (![a, b] : Fin 2 → Label) 1 c = ![a, c] := fun a b c => by funext j; fin_cases j <;> rfl
  have a := h 2 0 ![P, Q] x hx
  have b := h' 2 1 ![P', Q] x hx
  rw [(G 2 x).map_update_sub, u0, u0, sub_eq_zero] at a
  rw [(G 2 x).map_update_sub, u1, u1, sub_eq_zero] at b
  rw [a, b]

theorem exchange (hA : Axioms S G o) {P Q : Label} (hP : OddUp G o P) (hQ : OddUp G o Q) {p : Pt} (hp : p ≠ 0) :
    gg G Q P (-p) = -gg G P Q p := by
  have i1 := inj_e4 hp
  have sw : Injective (![e4 p, e4 0] : Fin 2 → E4) := inj2 (by rw [e4_origin]; exact e4_ne hp)
  have h := hA.points.odd 2 0 1 rfl ![oddPart o P, oddPart o Q] ![0, e4 p] i1 (oddPart_par o P) (oddPart_par o Q)
  have s1 : (![0, e4 p] : Fin 2 → E4) ∘ Equiv.swap 0 1 = ![e4 p, e4 0] := by
    funext j; fin_cases j <;> simp [e4_origin]
  have s2 : (![oddPart o P, oddPart o Q] : Fin 2 → Label) ∘ Equiv.swap 0 1 = ![oddPart o Q, oddPart o P] := by
    funext j; fin_cases j <;> simp
  rw [s1, s2, ← null_pair sw (oddPart_null hQ) (oddPart_null hP), ← null_pair i1 (oddPart_null hP) (oddPart_null hQ),
    shift_point hA.trans Q P hp, zero_sub] at h
  exact h

/-! ## The strip -/

/-- The function after the quarter turn in the direction `n`. -/
def strip (M : Mixture) (o : Ops) (P Q : Label) (n : X3) (z : ℂ) (x : X3) : ℂ :=
  M.W 2 ![o.rot (gate n, gateT n) P, o.rot (gate n, gateT n) Q] (cp (I * dot n x) fun k => x k + (I * z - dot n x) * n k)

theorem strip_mem {n : X3} (hn : ∑ k, n k ^ 2 = 1) {z : ℂ} {x : X3} (h : |z.re| < dot n x) :
    cp (I * dot n x) (fun k => (x k + (I * z - dot n x) * n k : ℂ)) ∈ tube 2 := by
  have d0 : 0 < dot n x := (abs_nonneg _).trans_lt h
  refine cp_mem (by simpa using d0) ?_
  have : ∀ k, ((x k : ℂ) + (I * z - dot n x) * n k).im = z.re * n k := fun k => by simp
  simp only [this, mul_pow, ← Finset.mul_sum, hn, mul_one]
  have e : (I * (dot n x : ℂ)).im = dot n x := by simp
  rw [e]; exact sq_lt_sq' (by linarith [neg_abs_le z.re]) ((le_abs_self _).trans_lt h)

theorem strip_axis (hA : Axioms S G o) (hB : Built S G o M) (P Q : Label) {n : X3} (hn : ∑ k, n k ^ 2 = 1) {x : X3} (h : 0 < dot n x) (s : ℝ) :
    strip M o P Q n (s * I) x = gg G P Q (s, x) := by
  have x0 : ((s, x) : Pt) ≠ 0 := fun e => by
    have : x = 0 := congrArg Prod.snd e
    simp [this, dot] at h
  have a : cp (I * dot n x) (fun k => (x k + (I * (s * I) - dot n x) * n k : ℂ)) =
      cp (((turn n (s, x)).1 : ℂ) * I) fun k => (((turn n (s, x)).2 k : ℝ) : ℂ) := by
    refine congr_arg₂ cp ?_ (funext fun k => ?_)
    · simp [turn, mul_comm]
    · simp only [turn]; push_cast; linear_combination (s * n k : ℂ) * I_mul_I
  rw [strip, a, axis hB _ _ (by simpa [turn] using h)]
  have := hA.rot.covariant 2 (gate n) (gateT n) (gate_unitary hn) (gateT_unitary hn) ![0, e4 (s, x)] ![0, e4 (turn n (s, x))] (inj_e4 x0)
    (fun j => by
      fin_cases j
      · simp [euc]
      · exact gate_euc hn (s, x)) ![P, Q]
  rw [gg, gg, ← this]
  congr 1
  funext j; fin_cases j <;> rfl

theorem strip_continuous (hB : Built S G o M) (P Q : Label) {n : X3} (hn : ∑ k, n k ^ 2 = 1) :
    ContinuousOn (uncurry (strip M o P Q n)) {p | |p.1.re| < dot n p.2} := by
  refine (differentiable_tube hB _ _).continuousOn.comp (Continuous.continuousOn ?_) fun p hp => strip_mem hn hp
  have d : Continuous fun p : ℂ × X3 => (dot n p.2 : ℂ) := by unfold dot; fun_prop
  exact cp_continuous (by fun_prop) fun k => by fun_prop

theorem strip_holo (hB : Built S G o M) (P Q : Label) {n : X3} (hn : ∑ k, n k ^ 2 = 1) (x : X3) :
    DifferentiableOn ℂ (fun z => strip M o P Q n z x) {z | |z.re| < dot n x} :=
  (differentiable_tube hB _ _).comp (cp_differentiable (by fun_prop) fun k => by fun_prop).differentiableOn fun _ hz => strip_mem hn hz

/-- The unit vector in the direction of `x`. -/
def unit (x : X3) : X3 := fun k => x k / r3 x

theorem r3_sq (x : X3) : r3 x ^ 2 = ∑ k, x k ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem unit_one {x : X3} (h : 0 < r3 x) : ∑ k, unit x k ^ 2 = 1 := by
  simp only [unit, div_pow, ← Finset.sum_div]
  rw [← r3_sq, div_self (by positivity)]

theorem unit_dot {x : X3} (h : 0 < r3 x) : dot (unit x) x = r3 x := by
  have : dot (unit x) x = (∑ k, x k ^ 2) / r3 x := by
    rw [dot, Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by rw [unit]; ring
  rw [this, ← r3_sq, pow_two, mul_div_assoc, div_self h.ne', mul_one]

theorem r3_pos {x : X3} (h : x ≠ 0) : 0 < r3 x := by
  refine (r3_nonneg x).lt_of_ne fun e => h ?_
  have := r3_sq x
  rw [← e] at this
  funext k
  have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (x k)).1 (by simpa using this.symm) k (Finset.mem_univ k)
  simpa using this

/-- The continuation to all `z` with `|Re z| < |x|`. -/
def wide (M : Mixture) (o : Ops) (P Q : Label) (z : ℂ) (x : X3) : ℂ := strip M o P Q (unit x) z x

theorem wide_axis (hA : Axioms S G o) (hB : Built S G o M) (P Q : Label) (s : ℝ) {x : X3} (h : x ≠ 0) :
    wide M o P Q (s * I) x = gg G P Q (s, x) :=
  strip_axis hA hB P Q (unit_one (r3_pos h)) (by rw [unit_dot (r3_pos h)]; exact r3_pos h) s

theorem wide_holo (hB : Built S G o M) (P Q : Label) (x : X3) : DifferentiableOn ℂ (fun z => wide M o P Q z x) {z | |z.re| < r3 x} := by
  by_cases h : 0 < r3 x
  · have := strip_holo (o := o) hB P Q (unit_one h) x
    rwa [unit_dot h] at this
  · intro z hz
    exact absurd ((abs_nonneg _).trans_lt (show |z.re| < r3 x from hz)) h

theorem wide_eq (hA : Axioms S G o) (hB : Built S G o M) (P Q : Label) {n : X3} (hn : ∑ k, n k ^ 2 = 1) {z : ℂ} {x : X3} (h : |z.re| < dot n x) :
    wide M o P Q z x = strip M o P Q n z x := by
  have d0 : 0 < dot n x := (abs_nonneg _).trans_lt h
  have x0 : x ≠ 0 := r3_ne (d0.trans_le (dot_le n x hn))
  have cU : Convex ℝ {z : ℂ | |z.re| < dot n x} := by
    have : {z : ℂ | |z.re| < dot n x} = Complex.reLm ⁻¹' Metric.ball 0 (dot n x) := by ext z; simp
    rw [this]; exact (convex_ball _ _).linear_preimage _
  refine eq_of_axis (isOpen_lt (by fun_prop) continuous_const) cU.isPreconnected
    ((wide_holo (o := o) hB P Q x).mono fun z hz => (show |z.re| < dot n x from hz).trans_le (dot_le n x hn)) (strip_holo hB P Q hn x) (s₀ := 0)
    (by simpa using d0) (Eventually.of_forall fun s => ?_) h
  rw [wide_axis hA hB P Q s x0, strip_axis hA hB P Q hn d0]

theorem wide_continuous (hA : Axioms S G o) (hB : Built S G o M) (P Q : Label) :
    ContinuousOn (uncurry (wide M o P Q)) {p | |p.1.re| < r3 p.2} := by
  rintro ⟨z, x⟩ h
  have h : |z.re| < r3 x := h
  have r0 : 0 < r3 x := (abs_nonneg _).trans_lt h
  have hn := unit_one r0
  have cd : Continuous fun p : ℂ × X3 => dot (unit x) p.2 := by unfold dot; fun_prop
  have oN : IsOpen {p : ℂ × X3 | |p.1.re| < dot (unit x) p.2} := isOpen_lt (by fun_prop) cd
  have mem : ((z, x) : ℂ × X3) ∈ {p : ℂ × X3 | |p.1.re| < dot (unit x) p.2} := by
    show |z.re| < dot (unit x) x
    rwa [unit_dot r0]
  refine (((strip_continuous (o := o) hB P Q hn).continuousAt (oN.mem_nhds mem)).congr ?_).continuousWithinAt
  filter_upwards [oN.mem_nhds mem] with p hp using (wide_eq hA hB P Q hn hp).symm

end RealFlux
