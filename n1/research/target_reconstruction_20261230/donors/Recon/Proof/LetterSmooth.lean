import LatticeDag.XiKernel
import Recon.Proof.LabelPoly
import Recon.Proof.MotionVars
import Recon.Stmt.PoincareParts

/-! # The node `LetterSmooth`, from `ParamSmooth`

The motions go from the test functions into the points of the correlation function, and the test functions keep their fixed compact supports.
The moved labels are finite sums with polynomial coefficients. Near a motion with ordered supports the moved points are different, so the
integrand is smooth. -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology

open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

variable {Label : Type} [AddCommGroup Label] [Module ℂ Label]

namespace Recon

namespace Motion


open WordSpaceForm

variable {S : Schwinger Label} {G : Points Label} {o : Ops Label}

/-! ## The moved point -/

/-- The entries of `A euc x Bᵀ`. -/
def ent (a b : Fin 2) (p : Mot × E4) : ℂ := ∑ c, ∑ d, p.1.1 a c * euc p.2 c d * p.1.2.1 b d

/-- The moved point, for all matrices. -/
def pt (p : Mot × E4) : E4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![(ent 0 0 p).re, -(ent 0 1 p).im, -(ent 0 1 p).re, -(ent 0 0 p).im] + p.1.2.2

theorem mot_fst (a c : Fin 2) : ContDiff ℝ ∞ fun m : Mot => m.1 a c := (contDiff_apply_apply ℝ ℂ a c).comp contDiff_fst

theorem mot_snd (a c : Fin 2) : ContDiff ℝ ∞ fun m : Mot => m.2.1 a c := (contDiff_apply_apply ℝ ℂ a c).comp (contDiff_fst.comp contDiff_snd)

theorem ent_smooth (a b : Fin 2) : ContDiff ℝ ∞ (ent a b) := by
  have e (c d : Fin 2) : ContDiff ℝ ∞ fun p : Mot × E4 => euc p.2 c d := by
    simp only [euc, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine ContDiff.sum fun μ _ => ContDiff.mul (Complex.ofRealCLM.contDiff.comp ?_) contDiff_const
    exact (contDiff_euclidean.1 contDiff_snd) μ
  refine ContDiff.sum fun c _ => ContDiff.sum fun d _ => ((ContDiff.mul ?_ (e c d)).mul ?_)
  · exact (mot_fst a c).comp contDiff_fst
  · exact (mot_snd b d).comp contDiff_fst

theorem pt_smooth : ContDiff ℝ ∞ pt := by
  refine ContDiff.add (contDiff_euclidean.2 fun i => ?_) (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))
  have r (a b) : ContDiff ℝ ∞ fun p => (ent a b p).re := Complex.reCLM.contDiff.comp (ent_smooth a b)
  have m (a b) : ContDiff ℝ ∞ fun p => (ent a b p).im := Complex.imCLM.contDiff.comp (ent_smooth a b)
  fin_cases i
  · exact r 0 0
  · exact (m 0 1).neg
  · exact (r 0 1).neg
  · exact (m 0 0).neg

theorem pt_mot {A B : SL2} {y x z : E4} (h : euc z = A.1 * euc x * B.1ᵀ) : pt (mot A B y, x) = z + y := by
  have e (a b) : ent a b (mot A B y, x) = euc z a b := by
    rw [h, Matrix.mul_apply, ent, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]; rfl
  rw [pt, e, e, Plane.euc_entries]
  congr 1
  ext i
  fin_cases i <;> simp

/-! ## The integral for fixed labels -/

theorem isOpen_injective (n : ℕ) : IsOpen {x : Fin n → E4 | Function.Injective x} := by
  have e : {x : Fin n → E4 | Function.Injective x} = ⋂ (i) (j) (_ : i ≠ j), {x | x i ≠ x j} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    exact ⟨fun h i j ne e => ne (h e), fun h i j e => by_contra fun ne => h i j ne e⟩
  rw [e]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
    isOpen_ne_fun (continuous_apply i) (continuous_apply j)

/-- The average of the correlation function over the moved points. -/
def avg (G : Points Label) {n : ℕ} (f : Fin n → Test) (W : Fin n → Label) (m : Fin n → Mot) : ℂ :=
  ∫ x : Fin n → E4, G n (fun j => pt (m j, x j)) W * ∏ j, f j (x j)

theorem avg_smooth (hP : ParamSmooth) (h : PointClauses S G o) {n : ℕ} {f : Fin n → Test} (c : ∀ j, HasCompactSupport (f j)) (W : Fin n → Label)
    {m : Fin n → Mot} (inj : ∀ x : Fin n → E4, (∀ j, x j ∈ tsupport (f j)) → Function.Injective fun j => pt (m j, x j)) :
    ContDiffAt ℝ ∞ (avg G f W) m := by
  let Q : Set (Fin n → E4) := Set.univ.pi fun j => tsupport (f j)
  have cQ : IsCompact Q := isCompact_univ_pi fun j => (c j).isCompact
  let q (p : (Fin n → Mot) × (Fin n → E4)) : Fin n → E4 := fun j => pt (p.1 j, p.2 j)
  have sq : ContDiff ℝ ∞ q := contDiff_pi.2 fun j =>
    pt_smooth.comp (((contDiff_apply ℝ Mot j).comp contDiff_fst).prodMk ((contDiff_apply ℝ E4 j).comp contDiff_snd))
  have oU : IsOpen (q ⁻¹' {x | Function.Injective x}) := (isOpen_injective n).preimage sq.continuous
  obtain ⟨O, V, oO, -, mO, QV, sub⟩ := generalized_tube_lemma (isCompact_singleton (x := m)) cQ oU (by
    rintro ⟨m', x⟩ ⟨rfl, hx⟩
    exact inj x fun j => hx j trivial)
  have out {x : Fin n → E4} (hx : x ∉ Q) : ∏ j, f j (x j) = 0 := by
    by_contra z; exact hx fun j _ => mem_of_prod z j
  have sm : ContDiffOn ℝ ∞ (fun p : (Fin n → Mot) × (Fin n → E4) => G n (q p) W * ∏ j, f j (p.2 j)) (O ×ˢ Set.univ) := by
    rintro ⟨m', x⟩ ⟨hm, -⟩
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases hx : x ∈ Q
    · have hi : q (m', x) ∈ {x | Function.Injective x} := sub ⟨hm, QV hx⟩
      have a : ContDiffAt ℝ ∞ (fun x => G n x W) (q (m', x)) := (h.smooth n W).contDiffAt ((isOpen_injective n).mem_nhds hi)
      refine (a.comp (m', x) sq.contDiffAt).mul (ContDiff.contDiffAt ?_)
      exact contDiff_prod fun j _ => (f j).smooth'.comp ((contDiff_apply ℝ E4 j).comp contDiff_snd)
    · have e : (fun p : (Fin n → Mot) × (Fin n → E4) => G n (q p) W * ∏ j, f j (p.2 j)) =ᶠ[𝓝 (m', x)] fun _ => 0 := by
        filter_upwards [(cQ.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds (show (m', x).2 ∈ Qᶜ from hx)] with p hp
        rw [out hp, mul_zero]
      exact contDiffAt_const.congr_of_eventuallyEq e
  exact (hP (Fin n → Mot) n O Q (fun m x => G n (q (m, x)) W * ∏ j, f j (x j)) oO cQ sm fun m' _ x hx => by
    beta_reduce; rw [out hx, mul_zero]).contDiffAt
    (oO.mem_nhds (mO rfl))

/-! ## The labels -/

theorem poly_smooth {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : MvPolynomial ι ℂ) {g : E → ι → ℂ}
    (hg : ∀ i, ContDiff ℝ ∞ fun s => g s i) : ContDiff ℝ ∞ fun s => p.eval (g s) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul, MvPolynomial.eval_X] using hp.mul (hg i)

/-- A moved label is a sum of fixed labels with smooth coefficients. -/
theorem label_smooth (o : Ops Label) (V : Label) : ∃ (k : ℕ) (W : Fin k → Label) (a : Fin k → Mot → ℂ), (∀ i, ContDiff ℝ ∞ (a i)) ∧
    ∀ A B y, o.rot (A, B) V = ∑ i, a i (mot A B y) • W i := by
  obtain ⟨k, W, p, h⟩ := labelPoly o V
  refine ⟨k, W, fun i m => (p i).eval fun q => if q.1 then m.1 q.2.1 q.2.2 else m.2.1 q.2.1 q.2.2, fun i => poly_smooth _ fun q => ?_,
    fun A B y => (h A B).trans (Finset.sum_congr rfl fun i _ => ?_)⟩
  obtain ⟨b, c, d⟩ := q
  cases b
  · exact mot_snd c d
  · exact mot_fst c d
  · congr 2

end Motion

open Motion

/-- **The node `LetterSmooth`.** -/
theorem letterSmooth_of (hP : ParamSmooth) : LetterSmooth Label := by
  classical
  intro S G o ax n V f c
  choose k W a sa ha using fun j => label_smooth o (V j)
  refine ⟨fun m => ∑ s : ∀ j, Fin (k j), (∏ j, a j (s j) (m j)) * avg G f (fun j => W j (s j)) m, fun A B y f' u e t => ?_⟩
  choose R hR using fun j => Xi.exists_rotation (A j) (B j) (u j).1 (u j).2
  have e' (j) (x : E4) : f' j (R j x + y j) = f j x := e j x (R j x) (hR j x)
  have p (j) (x : E4) : pt (mot (A j) (B j) (y j), x) = R j x + y j := pt_mot (hR j x)
  have supp (j) {x : E4} (hx : x ∈ tsupport (f j)) : R j x + y j ∈ tsupport (f' j) := by
    refine FieldNodes.tsupport_preimage (f' j) (u := fun x => R j x + y j) ((R j).continuous.add continuous_const) ?_
    rwa [show (f' j : E4 → ℂ) ∘ (fun x => R j x + y j) = f j from funext (e' j)]
  constructor
  · refine ContDiffAt.sum fun s _ => ContDiffAt.mul (ContDiff.contDiffAt ?_) (avg_smooth hP ax.points c _ fun x hx => ?_)
    · exact contDiff_prod fun j _ => (sa j (s j)).comp (contDiff_apply ℝ Mot j)
    · simp only [p]
      exact inj_of_mem t fun j => supp j (hx j)
  · have l : (fun j => o.rot (A j, B j) (V j)) = fun j => ∑ i, a j i (mot (A j) (B j) (y j)) • W j i := funext fun j => ha j _ _ _
    have key (s : ∀ j, Fin (k j)) : avg G f (fun j => W j (s j)) (fun j => mot (A j) (B j) (y j)) = S n (fun j => W j (s j)) f' := by
      rw [smeared_moved ax.points _ t R y e', avg]
      simp only [p]
    simp only [key]
    simp only [ax.points.kernel n _ _ t, ← integral_const_mul]
    rw [← integral_finsetSum _ fun s _ => (kernel_integrable ax.points _ t).const_mul _]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    beta_reduce
    rw [l, MultilinearMap.map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [MultilinearMap.map_smul_univ, smul_eq_mul, mul_assoc]

end Recon
