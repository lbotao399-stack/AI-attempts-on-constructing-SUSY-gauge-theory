import LatticeDag.XiKernel
import Recon.Proof.Rotations
import Recon.Stmt.PoincareParts

/-! # `OrbitSmooth`: the vector of a moved word is a smooth function of the motion

A moved word is at positive times if and only if the times `tau` of the moved supports are positive and increasing (`positive_moved`). This is an open
condition on the motion (`open_positive`). The smoothness is `GramSmooth` with the Gram function of `OrbitGram`. -/

noncomputable section

open scoped ContDiff InnerProductSpace Topology

open Filter Complex Matrix GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

variable {Label : Type} [AddCommGroup Label] [Module ℂ Label]

namespace Recon.Orbit


/-- The time of the point `x` after the motion `m`. -/
def tau (m : Mot) (x : E4) : ℝ := (∑ i, ∑ j, ∑ k, m.1 i j * euc x j k * m.2.1 i k).re / 2 + m.2.2 0

theorem tau_cont : Continuous fun p : Mot × E4 => tau p.1 p.2 := by
  have e (j k : Fin 2) : Continuous fun x : E4 => euc x j k := by
    simp only [euc, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have e' (j k : Fin 2) : Continuous fun p : Mot × E4 => euc p.2 j k := (e j k).comp continuous_snd
  unfold tau
  fun_prop

theorem tau_comp {X : Type} [TopologicalSpace X] {f : X → Mot} {g : X → E4} (cf : Continuous f) (cg : Continuous g) :
    Continuous fun x => tau (f x) (g x) := tau_cont.comp (g := fun p : Mot × E4 => tau p.1 p.2) (f := fun x => (f x, g x)) (cf.prodMk cg)

theorem euc_time (x : E4) : (∑ i, euc x i i).re = 2 * x 0 := by
  rw [Plane.euc_entries]; simp [Fin.sum_univ_two]; ring

theorem tau_eq {A B : SL2} {y x x' : E4} (h : euc x' = A.1 * euc x * B.1ᵀ) : tau (mot A B y) x = (x' + y) 0 := by
  have : (∑ i, ∑ j, ∑ k, A.1 i j * euc x j k * B.1 i k) = ∑ i, euc x' i i := by
    rw [h]
    simp only [Fin.sum_univ_two, Matrix.mul_apply, Matrix.transpose_apply]
    ring
  simp only [tau, mot, this, euc_time, PiLp.add_apply]
  ring

/-- The support of a moved function is the moved support. -/
theorem support_moved {A B : SL2} (hA : A.1 ∈ unitaryGroup (Fin 2) ℂ) (hB : B.1 ∈ unitaryGroup (Fin 2) ℂ) {y : E4} {f f' : Test}
    (h : ∀ x x', euc x' = A.1 * euc x * B.1ᵀ → f' (x' + y) = f x) : (HasCompactSupport f → HasCompactSupport f') ∧
      (∀ x' ∈ tsupport f', ∃ x ∈ tsupport f, x' 0 = tau (mot A B y) x) ∧ ∀ x ∈ tsupport f, ∃ x' ∈ tsupport f', x' 0 = tau (mot A B y) x := by
  obtain ⟨R, hR⟩ := Xi.exists_rotation A B hA hB
  let e : E4 ≃ₜ E4 := (Homeomorph.subRight y).trans R.symm.toHomeomorph
  have fe : (f' : E4 → ℂ) = f ∘ e := by
    funext x'
    have := h (e x') (x' - y) (by rw [← hR]; simp [e])
    rwa [sub_add_cancel] at this
  have te : tsupport f' = e ⁻¹' tsupport f := by rw [fe]; exact tsupport_comp_eq_preimage _ e
  have t (x : E4) : tau (mot A B y) x = (e.symm x) 0 := by rw [tau_eq (hR x)]; rfl
  refine ⟨fun c => ?_, fun x' hx => ⟨e x', by rwa [te] at hx, ?_⟩, fun x hx => ⟨e.symm x, by rw [te]; simpa using hx, (t x).symm⟩⟩
  · rw [fe]; exact c.comp_homeomorph e
  · rw [t, e.symm_apply_apply]

/-- The supports of the word `F` are at positive, increasing times after the motion `m`. -/
def PosAt (m : Mot) (F : Wd Label) : Prop :=
  F.Pairwise (fun p q => ∀ x ∈ tsupport p.2, ∀ z ∈ tsupport q.2, tau m x < tau m z) ∧ ∀ p ∈ F, ∀ x ∈ tsupport p.2, 0 < tau m x

/-- The times in the supports of the moved word. -/
theorem times_moved {o : Ops Label} {A B : SL2} (hA : A.1 ∈ unitaryGroup (Fin 2) ℂ) (hB : B.1 ∈ unitaryGroup (Fin 2) ℂ) {y : E4} {F F' : Wd Label}
    (r : Rigid o A B y F F') : (∀ q' ∈ F', ∀ z' ∈ tsupport q'.2, ∃ p' ∈ F, ∃ z ∈ tsupport p'.2, z' 0 = tau (mot A B y) z) ∧
      ∀ p' ∈ F, ∀ z ∈ tsupport p'.2, ∃ q' ∈ F', ∃ z' ∈ tsupport q'.2, z' 0 = tau (mot A B y) z := by
  induction r with
  | nil => simp
  | @cons p q F F' h r ih =>
    obtain ⟨-, s2, s3⟩ := support_moved hA hB h.2
    refine ⟨fun q' hq z hz => ?_, fun q' hq z hz => ?_⟩
    · obtain rfl | hq := List.mem_cons.1 hq
      · obtain ⟨w, hw, e⟩ := s2 z hz; exact ⟨p, .head _, w, hw, e⟩
      · obtain ⟨p', hp, e⟩ := ih.1 q' hq z hz; exact ⟨p', .tail _ hp, e⟩
    · obtain rfl | hq := List.mem_cons.1 hq
      · obtain ⟨w, hw, e⟩ := s3 z hz; exact ⟨q, .head _, w, hw, e⟩
      · obtain ⟨p', hp, e⟩ := ih.2 q' hq z hz; exact ⟨p', .tail _ hp, e⟩

theorem positive_moved {o : Ops Label} {A B : SL2} (hA : A.1 ∈ unitaryGroup (Fin 2) ℂ) (hB : B.1 ∈ unitaryGroup (Fin 2) ℂ) {y : E4} {F F' : Wd Label}
    (r : Rigid o A B y F F') (c : ∀ p ∈ F, HasCompactSupport p.2) : Positive F' ↔ PosAt (mot A B y) F := by
  induction r with
  | nil => simp [Positive, Ordered, PosAt]
  | @cons p q F F' h r ih =>
    have ih := ih fun p hp => c p (.tail _ hp)
    obtain ⟨s1, s2, s3⟩ := support_moved hA hB h.2
    have tail := times_moved hA hB r
    simp only [Positive, Ordered, PosAt, List.pairwise_cons, List.forall_mem_cons] at ih ⊢
    constructor
    · rintro ⟨⟨⟨c1, c2⟩, l1, l2⟩, p1, p2⟩
      obtain ⟨i1, i2⟩ := ih.1 ⟨⟨c2, l2⟩, p2⟩
      refine ⟨⟨fun p' hp x hx z hz => ?_, i1⟩, fun x hx => ?_, i2⟩
      · obtain ⟨x', hx', e⟩ := s3 x hx
        obtain ⟨q', hq, z', hz', e'⟩ := tail.2 p' hp z hz
        rw [← e, ← e']; exact l1 q' hq x' hx' z' hz'
      · obtain ⟨x', hx', e⟩ := s3 x hx
        rw [← e]; exact p1 x' hx'
    · rintro ⟨⟨l1, i1⟩, p1, i2⟩
      obtain ⟨⟨c2, l2⟩, p2⟩ := ih.2 ⟨i1, i2⟩
      refine ⟨⟨⟨s1 (c p (.head _)), c2⟩, fun q' hq x' hx' z' hz' => ?_, l2⟩, fun x' hx' => ?_, p2⟩
      · obtain ⟨x, hx, e⟩ := s2 x' hx'
        obtain ⟨p', hp, z, hz, e'⟩ := tail.1 q' hq z' hz'
        rw [e, e']; exact l1 p' hp x hx z hz
      · obtain ⟨x, hx, e⟩ := s2 x' hx'
        rw [e]; exact p1 x hx

theorem near_lt {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f g : X × Y → ℝ} (cf : Continuous f) (cg : Continuous g) {K : Set Y}
    (cK : IsCompact K) {m : X} (h : ∀ y ∈ K, f (m, y) < g (m, y)) : ∀ᶠ m' in 𝓝 m, ∀ y ∈ K, f (m', y) < g (m', y) :=
  cK.eventually_forall_of_forall_eventually fun y hy => (isOpen_lt cf cg).mem_nhds (h y hy)

theorem forall_get {F : Wd Label} {P : Label × Test → Prop} : (∀ p ∈ F, P p) ↔ ∀ i, P (F.get i) :=
  ⟨fun h i => h _ (F.get_mem i), fun h p hp => by obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hp; exact h i⟩

theorem open_positive {F : Wd Label} (c : ∀ p ∈ F, HasCompactSupport p.2) : IsOpen {m : Mot | PosAt m F} := by
  have t2 : Continuous fun p : Mot × E4 × E4 => tau p.1 p.2.1 := tau_comp continuous_fst (continuous_fst.comp continuous_snd)
  have t3 : Continuous fun p : Mot × E4 × E4 => tau p.1 p.2.2 := tau_comp continuous_fst (continuous_snd.comp continuous_snd)
  refine isOpen_iff_mem_nhds.2 fun m hm => ?_
  change ∀ᶠ m in 𝓝 m, PosAt m F
  simp only [PosAt, List.pairwise_iff_get, forall_get, Set.mem_setOf_eq] at hm c ⊢
  refine Filter.Eventually.and (eventually_all.2 fun i => eventually_all.2 fun j => ?_) (eventually_all.2 fun i => ?_)
  · by_cases ij : i < j
    swap
    · simp [ij]
    filter_upwards [near_lt t2 t3 ((c i).isCompact.prod (c j).isCompact) fun p hp => hm.1 i j ij _ hp.1 _ hp.2] with m' h _ x hx z hz
    exact h (x, z) ⟨hx, hz⟩
  · exact near_lt continuous_const tau_cont (c i).isCompact fun x hx => hm.2 i x hx

theorem mot_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {A B : E → SL2} {y : E → E4} (hA : ∀ i j, ContDiff ℝ ∞ fun p => (A p).1 i j)
    (hB : ∀ i j, ContDiff ℝ ∞ fun p => (B p).1 i j) (hy : ContDiff ℝ ∞ y) : ContDiff ℝ ∞ fun p => mot (A p) (B p) (y p) :=
  (contDiff_pi.2 fun i => contDiff_pi.2 (hA i)).prodMk ((contDiff_pi.2 fun i => contDiff_pi.2 (hB i)).prodMk hy)

end Recon.Orbit

namespace Recon

open Orbit

theorem orbitSmooth_of (g : OrbitGram Label) (gs : GramSmooth) : OrbitSmooth Label := by
  intro S G o ax K A B y hA hB hy u F Fp pF r p pp
  have ms := mot_smooth hA hB hy
  have iff (q) : Positive (Fp q) ↔ PosAt (mot (A q) (B q) (y q)) F := positive_moved (u q).1 (u q).2 (r q) pF.1.1
  have oO : IsOpen {q | Positive (Fp q)} := by
    simp only [iff]
    exact (open_positive pF.1.1).preimage ms.continuous
  refine ⟨oO.mem_nhds pp, ?_⟩
  obtain ⟨Φ, hΦ⟩ := g S G o ax K F F pF pF
  refine (gs (ℝ × ℝ) K.H _ (fun q => K.cls (Fp q)) oO fun z hz => ?_).contDiffAt (oO.mem_nhds pp)
  have h (z : (ℝ × ℝ) × (ℝ × ℝ)) (hz : z ∈ {q | Positive (Fp q)} ×ˢ {q | Positive (Fp q)}) :=
    hΦ _ _ _ _ _ _ _ _ (u z.1).1 (u z.1).2 (u z.2).1 (u z.2).2 (r z.1) (r z.2) hz.1 hz.2
  have mm : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × (ℝ × ℝ) => (mot (A z.1) (B z.1) (y z.1), mot (A z.2) (B z.2) (y z.2)) :=
    (ms.comp contDiff_fst).prodMk (ms.comp contDiff_snd)
  exact (((h z hz).1.comp z mm.contDiffAt).contDiffWithinAt).congr (fun z hz => (h z hz).2) (h z hz).2

end Recon
