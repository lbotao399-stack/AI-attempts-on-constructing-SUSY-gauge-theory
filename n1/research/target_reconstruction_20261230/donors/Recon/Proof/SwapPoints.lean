import Recon.Proof.Boundary
import Recon.Proof.WedgeExchange

/-! # The node `SwapPoints`, from `WedgeExchange` and `PairBoundary` -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology

open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

namespace Recon.Wedge

variable {Label : Type} [AddCommGroup Label] [Module ℂ Label]

/-! ## Neighbours -/

theorem nb_append {k n : ℕ} (a b : Fin (k + n)) (h : a.val + 1 = b.val) :
    (∃ a' b' : Fin k, a = Fin.castAdd n a' ∧ b = Fin.castAdd n b' ∧ a'.val + 1 = b'.val) ∨
    (∃ (a' : Fin k) (b' : Fin n), a = Fin.castAdd n a' ∧ b = Fin.natAdd k b' ∧ a'.val + 1 = k ∧ b'.val = 0) ∨
    ∃ a' b' : Fin n, a = Fin.natAdd k a' ∧ b = Fin.natAdd k b' ∧ a'.val + 1 = b'.val := by
  by_cases hb : b.val < k
  · exact .inl ⟨⟨a, by omega⟩, ⟨b, hb⟩, rfl, rfl, h⟩
  by_cases ha : a.val < k
  · exact .inr (.inl ⟨⟨a, ha⟩, ⟨b.val - k, by omega⟩, rfl, Fin.ext (by simp; omega), by simp; omega, by simp; omega⟩)
  · exact .inr (.inr ⟨⟨a.val - k, by omega⟩, ⟨b.val - k, by omega⟩, Fin.ext (by simp; omega), Fin.ext (by simp; omega), by simp; omega⟩)

theorem nb_cons {n : ℕ} (a b : Fin (n + 1)) (h : a.val + 1 = b.val) :
    (∃ b' : Fin n, a = 0 ∧ b = b'.succ ∧ b'.val = 0) ∨ ∃ a' b' : Fin n, a = a'.succ ∧ b = b'.succ ∧ a'.val + 1 = b'.val := by
  by_cases ha : a.val = 0
  · exact .inl ⟨⟨b.val - 1, by omega⟩, Fin.ext ha, Fin.ext (by simp; omega), by simp; omega⟩
  · exact .inr ⟨⟨a.val - 1, by omega⟩, ⟨b.val - 1, by omega⟩, Fin.ext (by simp; omega), Fin.ext (by simp; omega), by simp; omega⟩

/-- The two places. -/
def pi (k m : ℕ) : Fin (k + (m + 1 + 1)) := Fin.natAdd k 0

def pj (k m : ℕ) : Fin (k + (m + 1 + 1)) := Fin.natAdd k 1

theorem app_swap {α : Type*} {k m : ℕ} (u : Fin k → α) (a b : α) (c : Fin m → α) :
    (Fin.append u (Fin.cons a (Fin.cons b c) : Fin (m + 1 + 1) → α)) ∘ Equiv.swap (pi k m) (pj k m) = Fin.append u (Fin.cons b (Fin.cons a c)) := by
  funext l
  have e1 : (Fin.cons a (Fin.cons b c) : Fin (m + 1 + 1) → α) 1 = b := rfl
  have e2 : (Fin.cons b (Fin.cons a c) : Fin (m + 1 + 1) → α) 1 = a := rfl
  refine Fin.addCases (fun l => ?_) (fun l => ?_) l
  · rw [Function.comp, Equiv.swap_apply_of_ne_of_ne (by simp [pi, Fin.ext_iff]; omega) (by simp [pj, Fin.ext_iff]; omega)]
    simp
  · refine Fin.cases ?_ (fun l => Fin.cases ?_ (fun l => ?_) l) l
    · change Fin.append u _ (Equiv.swap (pi k m) (pj k m) (pi k m)) = _
      rw [Equiv.swap_apply_left, pj, Fin.append_right, Fin.append_right, e1]; rfl
    · change Fin.append u _ (Equiv.swap (pi k m) (pj k m) (pj k m)) = Fin.append u _ (pj k m)
      rw [Equiv.swap_apply_right, pi, pj, Fin.append_right, Fin.append_right, e2]; rfl
    · rw [Function.comp, Equiv.swap_apply_of_ne_of_ne (by simp [pi, Fin.ext_iff]) (by simp [pj, Fin.ext_iff])]
      simp

/-! ## The points -/

variable {k m : ℕ} (z : Fin k → Fin 4 → ℂ) (z' : Fin m → Fin 4 → ℂ)

def bra : Fin k → Fin 4 → ℂ := fun j μ => conj (z j.rev μ)

/-- The point in `PairBoundary`. -/
def pt2 (ε : ℝ) (x y : E4) : Fin (k + (m + 1 + 1)) → Fin 4 → ℂ :=
  Fin.append (bra z) (Fin.cons (up ε x) (upAll ε (Fin.cons (up ε y) (upAll ε z') : Fin (m + 1) → Fin 4 → ℂ)))

theorem pt2_eq (ε : ℝ) (x y : E4) : pt2 z z' ε x y = Fin.append (bra z) (Fin.cons (up ε x) (Fin.cons (up (ε + ε) y) (upAll (ε + ε) z'))) := by
  have : (upAll ε (Fin.cons (up ε y) (upAll ε z') : Fin (m + 1) → Fin 4 → ℂ)) = Fin.cons (up (ε + ε) y) (upAll (ε + ε) z') := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · funext μ; by_cases h : μ = 0 <;> simp [upAll, up, h]; ring
    · simp only [Fin.cons_succ]
      rw [← upAll_upAll]; rfl
  rw [pt2, this]

theorem im_up (ε : ℝ) (x : E4) : (up ε x 0).im = ε ∧ ∀ s : Fin 3, (up ε x s.succ).im = 0 := by
  constructor
  · simp [up]
  · intro s; simp [up, Fin.succ_ne_zero]

variable {z z'} (hz : z ∈ tubeP k) (hz' : z' ∈ tubeP m)

include hz hz'

/-- All neighbours, except the two fields, are in the open cone. -/
theorem pt2_nb {ε : ℝ} (hε : 0 ≤ ε) (x y : E4) (a b : Fin (k + (m + 1 + 1))) (ab : a.val + 1 = b.val) (n : a ≠ pi k m) :
    Fwd fun μ => pt2 z z' ε x y b μ - pt2 z z' ε x y a μ := by
  rw [mem_tubeP] at hz hz'
  rw [pt2_eq]
  rcases nb_append a b ab with ⟨a, b, rfl, rfl, h⟩ | ⟨a, b, rfl, rfl, ha, hb⟩ | ⟨a, b, rfl, rfl, h⟩
  · simp only [Fin.append_left, bra]
    have := hz.1 b.rev a.rev (by simp [Fin.val_rev]; omega)
    simp only [Fwd, Complex.sub_im, Complex.conj_im] at this ⊢
    simpa [sub_eq_add_neg, add_comm] using this
  · obtain rfl : b = 0 := Fin.ext hb
    simp only [Fin.append_left, Fin.append_right, bra, Fin.cons_zero]
    obtain ⟨p, q⟩ := hz.2 a.rev (by simp [Fin.val_rev]; omega)
    simp only [Fwd, Complex.sub_im, Complex.conj_im, (im_up ε x).1, (im_up ε x).2, sub_neg_eq_add, zero_add]
    exact ⟨by linarith, q.trans_le (by gcongr; linarith)⟩
  · rcases nb_cons a b (by simpa using h) with ⟨b, rfl, rfl, hb⟩ | ⟨a, b, rfl, rfl, h⟩
    · exact absurd rfl n
    simp only [Fin.append_right, Fin.cons_succ]
    rcases nb_cons a b (by simpa using h) with ⟨b, rfl, rfl, hb⟩ | ⟨a, b, rfl, rfl, h⟩
    · simp only [Fin.cons_succ, Fin.cons_zero]
      have := hz'.2 b hb
      simpa [Fwd, upAll, im_up, Fin.succ_ne_zero] using this
    · simp only [Fin.cons_succ]
      have := hz'.1 a b (by simpa using h)
      simpa [Fwd, upAll, Fin.succ_ne_zero] using this

omit hz hz' in
theorem pt2_two (ε : ℝ) (x y : E4) (μ : Fin 4) : pt2 z z' ε x y (pj k m) μ - pt2 z z' ε x y (pi k m) μ = up (ε + ε) y μ - up ε x μ := by
  rw [pt2_eq, pj, pi, Fin.append_right, Fin.append_right]; rfl

theorem pt2_tube {ε : ℝ} (hε : 0 < ε) (x y : E4) : pt2 z z' ε x y ∈ tube (k + (m + 1 + 1)) := by
  rw [mem_tube]
  intro a b ab
  by_cases n : a = pi k m
  · subst n
    obtain rfl : b = pj k m := Fin.ext (by rw [← ab]; simp [pi, pj])
    simp only [pt2_two, Fwd, Complex.sub_im, (im_up _ _).1, (im_up _ _).2]
    refine ⟨by linarith, ?_⟩
    simp; positivity
  · exact pt2_nb hz hz' hε.le x y a b ab n

theorem pt2_wedge {e : Fin 3 → ℝ} {x y : E4} (w : |y 0 - x 0| < ∑ s : Fin 3, e s * (y s.succ - x s.succ)) :
    pt2 z z' 0 x y ∈ atWedge e (pi k m) (pj k m) := by
  refine ⟨fun a b ab n => pt2_nb hz hz' le_rfl x y a b ab n, fun μ => ?_, ?_⟩
  · rw [pt2_two]; simp [up]
  · simp only [pt2_two]; simpa [up] using w

omit hz hz' in
theorem pt2_swap (x y : E4) : pt2 z z' 0 y x ∘ Equiv.swap (pi k m) (pj k m) = pt2 z z' 0 x y := by
  rw [pt2_eq, pt2_eq, app_swap]; simp

omit hz hz' in
theorem pt2_cont : Continuous fun q : ℝ × (E4 × E4) => pt2 z z' q.1 q.2.1 q.2.2 := by
  refine continuous_pi fun j => ?_
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp only [pt2, Fin.append_left]; exact continuous_const
  · simp only [pt2, Fin.append_right]
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j <;> refine continuous_pi fun μ => ?_ <;> by_cases h : μ = 0 <;>
      simp [up, upAll, h] <;> fun_prop

/-! ## The limit -/

omit hz hz' in
/-- The integral of a function that is continuous near a compact set. -/
theorem lim_int {ι : Type*} [Fintype ι] {φ : E4 × E4 → ℂ} (cφ : Continuous φ) {K : Set (E4 × E4)} (cK : IsCompact K) (z0 : ∀ q ∉ K, φ q = 0)
    {N : Set (ι → Fin 4 → ℂ)} (oN : IsOpen N) {E : (ι → Fin 4 → ℂ) → ℂ} (cE : ContinuousOn E N) {P : ℝ → E4 × E4 → ι → Fin 4 → ℂ}
    (cP : Continuous fun q : ℝ × (E4 × E4) => P q.1 q.2) (m : ∀ q ∈ K, P 0 q ∈ N) :
    Tendsto (fun ε => ∫ q, φ q * E (P ε q)) (𝓝[>] 0) (𝓝 (∫ q, φ q * E (P 0 q))) ∧
      ∀ᶠ ε in 𝓝[>] 0, (∀ q ∈ K, P ε q ∈ N) ∧ Integrable fun q => φ q * E (P ε q) := by
  obtain ⟨u, v, ou, ov, hu, hv, uv⟩ := generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ))) cK (oN.preimage cP) (by
    rintro ⟨t, p⟩ ⟨rfl, hp⟩; exact m p hp)
  have u0 : (0 : ℝ) ∈ u := hu rfl
  have c : ContinuousOn (Function.uncurry fun ε q => φ q * E (P ε q)) (u ×ˢ Set.univ) := by
    rintro ⟨ε, q⟩ ⟨hε, _⟩
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hq : q ∈ K
    · have : P ε q ∈ N := uv (Set.mk_mem_prod hε (hv hq))
      exact (cφ.comp continuous_snd).continuousAt.mul (ContinuousAt.comp
        (f := fun q : ℝ × (E4 × E4) => P q.1 q.2) (cE.continuousAt (oN.mem_nhds this)) cP.continuousAt)
    · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [(cK.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds (show (ε, q) ∈ Prod.snd ⁻¹' Kᶜ from hq)] with r hr
      simp [Function.uncurry, z0 _ hr]
  have ci := continuousOn_integral_of_compact_support (μ := (volume : Measure (E4 × E4))) cK c (fun ε q _ hq => by simp [z0 _ hq])
  refine ⟨((ci.continuousAt (ou.mem_nhds u0)).tendsto).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (ou.mem_nhds u0)] with ε hε
  refine ⟨fun q hq => uv (Set.mk_mem_prod hε (hv hq)), ?_⟩
  refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.intro cK fun q hq => by simp [z0 _ hq])
  exact c.comp_continuous (f := fun q => (ε, q)) (by fun_prop) fun q => ⟨hε, trivial⟩

omit hz hz' in
theorem _root_.Recon.swapPoints_of (hW : WedgeExchange Label) (hB : PairBoundary) : SwapPoints Label := by
  intro S G o ax K U Ω φ c κ hκ A hA W cW gW P Q s st e he h g ch cg iw k m V V' z hz z' hz'
  let KK : Set (E4 × E4) := tsupport h ×ˢ tsupport g
  have cK : IsCompact KK := IsCompact.prod ch cg
  let i := pi k m
  let j := pj k m
  let L : Fin (k + (m + 1 + 1)) → Label := Fin.append (fun j => o.star (V j.rev)) (Fin.cons P (Fin.cons Q V'))
  have Li : L i = P := by simp only [L, i, pi, Fin.append_right]; rfl
  have Lj : L j = Q := by simp only [L, j, pj, Fin.append_right]; rfl
  have c0 : Continuous fun q : E4 × E4 => pt2 z z' 0 q.1 q.2 := pt2_cont.comp (by fun_prop : Continuous fun q : E4 × E4 => ((0 : ℝ), q))
  obtain ⟨N, oN, CN, E, cE, E1, E2⟩ := hW S G o ax _ (W _) (fun V => (cW _ V).1) (fun V x hx => gW _ V x hx) i j (by simp [i, j, pi, pj]) L s
    (by rw [Li, Lj]; exact st) e he ((fun q : E4 × E4 => pt2 z z' 0 q.1 q.2) '' KK) (cK.image c0) (by
      rintro _ ⟨q, hq, rfl⟩; exact pt2_wedge hz hz' (iw _ hq.1 _ hq.2))
  have m0 (q) (hq : q ∈ KK) : pt2 z z' 0 q.1 q.2 ∈ N := CN ⟨q, hq, rfl⟩
  let f : E4 × E4 → ℂ := fun q => h q.1 * g q.2
  have cf : Continuous f := (h.continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd)
  have f0 (q) (hq : q ∉ KK) : f q = 0 := by
    by_cases a : q.1 ∈ tsupport h
    · have : q.2 ∉ tsupport g := fun b => hq ⟨a, b⟩
      simp [f, image_eq_zero_of_notMem_tsupport this]
    · simp [f, image_eq_zero_of_notMem_tsupport a]
  -- the first order
  obtain ⟨t1, v1⟩ := lim_int cf cK f0 oN cE (P := fun ε q => pt2 z z' ε q.1 q.2) pt2_cont m0
  have l1 := hB _ c κ hκ A hA W cW k m V V' P Q z hz z' hz' h g ch cg
  have r1 : ⟪(A k V z : K.H), (φ P h (φ Q g (A m V' z')) : K.H)⟫_ℂ = ∫ q, f q * E (pt2 z z' 0 q.1 q.2) := by
    refine tendsto_nhds_unique (l1.congr' ?_) t1
    filter_upwards [v1, self_mem_nhdsWithin] with ε ⟨mN, ig⟩ hε
    change _ = ∫ q, f q * E (pt2 z z' ε q.1 q.2) ∂((volume : Measure E4).prod volume)
    rw [integral_prod _ ig]
    refine integral_congr_ae (Eventually.of_forall fun x => integral_congr_ae (Eventually.of_forall fun y => ?_))
    change h x * g y * W _ L (pt2 z z' ε x y) = h x * g y * E (pt2 z z' ε x y)
    by_cases q : (x, y) ∈ KK
    · rw [E1 _ (mN _ q) (pt2_tube hz hz' hε x y)]
    · rw [show h x * g y = 0 from f0 _ q, zero_mul, zero_mul]
  -- the other order
  let P2 : ℝ → E4 × E4 → Fin (k + (m + 1 + 1)) → Fin 4 → ℂ := fun ε q => pt2 z z' ε q.2 q.1 ∘ Equiv.swap i j
  have cP2 : Continuous fun q : ℝ × (E4 × E4) => P2 q.1 q.2 :=
    (comp_diff (Equiv.swap i j)).continuous.comp (pt2_cont.comp (by fun_prop : Continuous fun q : ℝ × (E4 × E4) => (q.1, (q.2.2, q.2.1))))
  have e0 (q : E4 × E4) : P2 0 q = pt2 z z' 0 q.1 q.2 := pt2_swap _ _
  obtain ⟨t2, v2⟩ := lim_int cf cK f0 oN cE (P := P2) cP2 (fun q hq => by rw [e0]; exact m0 q hq)
  have l2 := (hB _ c κ hκ A hA W cW k m V V' Q P z hz z' hz' g h cg ch).const_mul s
  have r2 : s * ⟪(A k V z : K.H), (φ Q g (φ P h (A m V' z')) : K.H)⟫_ℂ = ∫ q, f q * E (P2 0 q) := by
    refine tendsto_nhds_unique (l2.congr' ?_) t2
    filter_upwards [v2, self_mem_nhdsWithin] with ε ⟨mN, ig⟩ hε
    change _ = ∫ q, f q * E (P2 ε q) ∂((volume : Measure E4).prod volume)
    rw [integral_prod_symm _ ig, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    beta_reduce
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change s * (g y * h x * W _ (Fin.append (fun j => o.star (V j.rev)) (Fin.cons Q (Fin.cons P V'))) (pt2 z z' ε y x)) = h x * g y * E (P2 ε (x, y))
    by_cases q : (x, y) ∈ KK
    · have back : P2 ε (x, y) ∘ Equiv.swap i j = pt2 z z' ε y x := by
        funext l; simp [P2]
      rw [E2 _ (mN _ q) (by rw [back]; exact pt2_tube hz hz' hε y x), back, show L ∘ Equiv.swap i j = _ from app_swap _ _ _ _]
      ring
    · have := f0 _ q
      simp only [f] at this
      rw [mul_comm (g y), this]; ring
  simp only [e0] at r2
  rw [r1, r2]

end Recon.Wedge
