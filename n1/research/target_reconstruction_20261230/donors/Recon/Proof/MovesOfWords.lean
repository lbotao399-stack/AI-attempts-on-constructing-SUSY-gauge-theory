import Recon.Compose.Points
import Recon.Proof.Rotations
import Recon.Proof.TubeLorentz

/-! # The node `MovesOfWords`

Both sides of `Moves` are holomorphic in the tube. At Euclidean points at positive times they agree, because their averages are the words. -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology

open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

namespace Recon

variable {Label : Type} [AddCommGroup Label] [Module ℂ Label]

variable {k : ℕ}

/-- The supports of a positive word are at positive, increasing times. -/
theorem later_of_positive {V : Fin k → Label} {f : Fin k → Test} (p : Positive (word V f)) :
    (∀ j, HasCompactSupport (f j)) ∧ (Set.univ.pi fun j => tsupport (f j)) ⊆ later k := by
  constructor
  · intro j
    exact p.1.1 (V j, f j) (by rw [word, List.mem_ofFn]; exact ⟨j, rfl⟩)
  · intro x hx
    have s : ∀ j, x j ∈ tsupport (f j) := fun j => hx j trivial
    have q := p.1.2
    rw [word, List.pairwise_ofFn] at q
    exact ⟨fun i j ij => q ij _ (s i) _ (s j), fun j => p.2 (V j, f j) (by rw [word, List.mem_ofFn]; exact ⟨j, rfl⟩) _ (s j)⟩

theorem prod_zero (f : Fin k → Test) {x : Fin k → E4} (hx : x ∉ Set.univ.pi fun j => tsupport (f j)) : ∏ j, f j (x j) = 0 := by
  simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
  obtain ⟨j, hj⟩ := hx
  exact Finset.prod_eq_zero (Finset.mem_univ j) (image_eq_zero_of_notMem_tsupport hj)

theorem integrable_word {f : Fin k → Test} (cf : ∀ j, HasCompactSupport (f j)) (sf : (Set.univ.pi fun j => tsupport (f j)) ⊆ later k)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : (Fin k → E4) → E} (hF : ContinuousOn F (later k)) :
    Integrable fun x => (∏ j, f j (x j)) • F x := by
  have s : Function.support (fun x => (∏ j, f j (x j)) • F x) ⊆ Set.univ.pi fun j => tsupport (f j) := fun x hx => by
    by_contra n; exact hx (by simp [prod_zero f n])
  rw [← integrableOn_iff_integrable_of_support_subset s]
  have cp : Continuous fun x : Fin k → E4 => ∏ j, f j (x j) :=
    continuous_finsetProd _ fun j _ => (f j).continuous.comp (continuous_apply j)
  exact (cp.continuousOn.smul (hF.mono sf)).integrableOn_compact (isCompact_univ_pi cf)

/-- The matrix element of a word is the average of the matrix elements at Euclidean points. -/
theorem inner_word {S : Schwinger Label} {o : Ops Label} {K : Space S o} {U : PoincareRep K.H} {Ω φ} {κ : ℝ → Test}
    {A : ∀ k, (Fin k → Label) → (Fin k → Fin 4 → ℂ) → U.smooth} (hA : PointField (raw K U Ω φ) κ A) {V : Fin k → Label}
    (av : IsAverage K A V) {f : Fin k → Test} (p : Positive (word V f)) (y : K.H) :
    ⟪y, K.cls (word V f)⟫_ℂ = ∫ x : Fin k → E4, (∏ j, f j (x j)) * ⟪y, (A k V (euclid x) : K.H)⟫_ℂ := by
  obtain ⟨cf, sf⟩ := later_of_positive p
  have cA : ContinuousOn (fun x => (A k V (euclid x) : K.H)) (later k) :=
    (hA.cont k V).comp euclid_continuous.continuousOn fun x hx => euclid_memP hx
  rw [av f p, ← integral_inner (integrable_word cf sf cA)]
  simp only [inner_smul_right]

theorem tubeP_convex_moves (k : ℕ) : Convex ℝ (tubeP k) := by
  intro z hz w hw a b ha hb ab
  have := tube_convex hz hw ha hb ab
  have e : (Fin.cons 0 (a • z + b • w) : Fin (k + 1) → Fin 4 → ℂ) =
      a • (Fin.cons 0 z : Fin (k + 1) → Fin 4 → ℂ) + b • (Fin.cons 0 w : Fin (k + 1) → Fin 4 → ℂ) := by
    funext j; refine Fin.cases ?_ (fun j => ?_) j <;> simp
  change Fin.cons 0 _ ∈ tube (k + 1)
  rw [e]; exact this

theorem tubeP_isOpen (k : ℕ) : IsOpen (tubeP k) := by
  have c : Continuous fun z : Fin k → Fin 4 → ℂ => (Fin.cons 0 z : Fin (k + 1) → Fin 4 → ℂ) :=
    continuous_pi fun j => Fin.cases (by simpa using continuous_const) (fun j => by simpa using continuous_apply j) j
  exact tube_open.preimage c

/-- `clor B` is complex linear, so it is holomorphic. -/
theorem clor_diff (B : SL2) : Differentiable ℂ (clor B : (Fin k → Fin 4 → ℂ) → _) := by
  let L : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) :=
    { toFun := fun v μ => (lorentz B (rp v) μ : ℂ) + (lorentz B (ip v) μ : ℂ) * I
      map_add' := fun v w => by
        have r : rp (v + w) = rp v + rp w := by ext; simp [rp]
        have i : ip (v + w) = ip v + ip w := by ext; simp [ip]
        funext μ; simp only [r, i, map_add, PiLp.add_apply, Pi.add_apply]; push_cast; ring
      map_smul' := fun c v => by
        have r : rp (c • v) = c.re • rp v - c.im • ip v := by ext; simp [rp, ip]
        have i : ip (c • v) = c.re • ip v + c.im • rp v := by ext; simp [rp, ip]
        funext μ
        simp only [r, i, map_add, map_sub, map_smul, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        apply Complex.ext <;> simp }
  refine differentiable_pi.mpr fun j => ?_
  exact L.toContinuousLinearMap.differentiable.comp (differentiable_apply j)

theorem later_nonempty (k : ℕ) : ∃ x, x ∈ later k := by
  refine ⟨fun j => ((j.val : ℝ) + 1) • e0, fun i j ij => ?_, fun j => ?_⟩
  · simp [e0]; exact ij
  · simp [e0]; positivity

theorem movesOfWords : MovesOfWords Label := by
  intro S G o ax K U Ω φ c κ hκ A hA av B B' hw k V z hz
  change U.lor B (A k V z) = (A k (fun j => o.rot (B, B') (V j)) (clor B z) : K.H)
  set W : Fin k → Label := fun j => o.rot (B, B') (V j)
  refine ext_inner_left ℂ fun y => ?_
  let f (z : Fin k → Fin 4 → ℂ) : ℂ := ⟪(U.lor B).symm y, (A k V z : K.H)⟫_ℂ
  let g (z : Fin k → Fin 4 → ℂ) : ℂ := ⟪y, (A k W (clor B z) : K.H)⟫_ℂ
  have adj (v : K.H) : ⟪y, U.lor B v⟫_ℂ = ⟪(U.lor B).symm y, v⟫_ℂ := by
    rw [← (U.lor B).inner_map_map ((U.lor B).symm y), LinearIsometryEquiv.apply_symm_apply]
  have hf : DifferentiableOn ℂ f (tubeP k) := hA.hol k V _
  have hg : DifferentiableOn ℂ g (tubeP k) := (hA.hol k W y).comp (clor_diff B).differentiableOn fun z hz => tubeLorentz.1 B k z hz
  have E : ContinuousOn (euclid : (Fin k → E4) → _) (later k) := euclid_continuous.continuousOn
  have cf : ContinuousOn (fun x => f (euclid x)) (later k) := hf.continuousOn.comp E fun x hx => euclid_memP hx
  have cg : ContinuousOn (fun x => g (euclid x)) (later k) := hg.continuousOn.comp E fun x hx => euclid_memP hx
  have eq : ∀ x ∈ later k, f (euclid x) - g (euclid x) = 0 := by
    refine zero_of_products (later_open k) (cf.sub cg) fun h ch sh => ?_
    by_cases ne : ∀ j, (tsupport (h j)).Nonempty
    swap
    · push Not at ne
      obtain ⟨j, hj⟩ := ne
      have z (x : Fin k → E4) : ∏ j, h j (x j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (image_eq_zero_of_notMem_tsupport (by rw [hj]; exact Set.notMem_empty _))
      simp [z]
    have p := word_positive V ch sh ne
    have q := hw k V h p y
    rw [adj, inner_word hA (av k V) p] at q
    have d : (fun x => (f (euclid x) - g (euclid x)) * ∏ j, h j (x j)) =
        fun x => (∏ j, h j (x j)) • f (euclid x) - (∏ j, h j (x j)) • g (euclid x) := by
      funext x; simp only [smul_eq_mul]; ring
    rw [d, integral_sub (integrable_word ch sh cf) (integrable_word ch sh cg)]
    exact sub_eq_zero.mpr q
  obtain ⟨x, hx⟩ := later_nonempty k
  rw [adj]
  exact euclidUnique k (tubeP k) (tubeP_isOpen k) (tubeP_convex_moves k) f g hf hg x (euclid_memP hx)
    (((later_open k).mem_nhds hx |> fun h => mem_of_superset h fun y hy => sub_eq_zero.mp (eq y hy))) hz

end Recon
