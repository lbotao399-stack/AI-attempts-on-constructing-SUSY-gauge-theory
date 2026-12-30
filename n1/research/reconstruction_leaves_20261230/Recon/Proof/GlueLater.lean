import Recon.Proof.SmoothTools

/-!
# Node `GlueLater`

The local kernels are unique, because a continuous function near a point is determined by tests with small supports (`zero_local`). So the values
`g V x x` are linear in each label and agree with every local kernel near its centre. The words of all ordered tests follow
with a cutting in small pieces.
-/

noncomputable section
open scoped ContDiff SchwartzMap Topology ComplexConjugate
open MeasureTheory Filter Function Metric GoT LatticeGap LatticeDag LatticeDag.Xi LatticeDag.Split LatticeDag.BoundsSplit LatticeDag.FieldNodes
  SchwartzKernel

namespace Recon.Smooth
namespace Glue

variable {k : ℕ}

/-- Tests that vanish outside a closed set. -/
def van (A : Set E4) : Submodule ℂ Test where
  carrier := {h | ∀ x ∉ A, h x = 0}
  add_mem' {a b} ha hb x hx := by change a x + b x = 0; rw [ha x hx, hb x hx, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' c a ha x hx := by change c * a x = 0; rw [ha x hx, mul_zero]

theorem van_tsupport {A : Set E4} (hA : IsClosed A) {h : Test} (hh : h ∈ van A) : tsupport h ⊆ A :=
  closure_minimal (fun x hx => by by_contra n; exact hx (hh x n)) hA

theorem mem_van {A : Set E4} {h : Test} (hh : tsupport h ⊆ A) : h ∈ van A := fun _ hx => image_eq_zero_of_nmem_tsupport fun q => hx (hh q)

theorem ordered_mono {f h : Fin k → Test} (hf : TimeOrdered f) (s : ∀ j, tsupport (h j) ⊆ tsupport (f j)) : TimeOrdered h :=
  ⟨fun j => (hf.1 j).of_isClosed_subset (isClosed_tsupport _) (s j), fun i j l x hx y hy => hf.2 i j l x (s i hx) y (s j hy)⟩

/-- On tests with supports in those of an ordered family the functional is multilinear. -/
def rest {T : (Fin k → Label) → (Fin k → Test) → ℂ} (h : OrderedMulti T) (V : Fin k → Label) {f : Fin k → Test} (hf : TimeOrdered f) :
    MultilinearMap ℂ (fun j : Fin k => van (tsupport (f j))) ℂ :=
  have ord : ∀ u : (j : Fin k) → van (tsupport (f j)), TimeOrdered fun j => (u j : Test) :=
    fun u => ordered_mono hf fun j => van_tsupport (isClosed_tsupport _) (u j).2
  have up : ∀ (u : (j : Fin k) → van (tsupport (f j))) (a : Fin k) (x : van (tsupport (f a))),
      (fun j => (update u a x j : Test)) = update (fun j => (u j : Test)) a x := fun u a x => by
    funext j
    by_cases e : j = a
    · subst e; simp
    · simp [e]
  { toFun := fun u => T V fun j => (u j : Test)
    map_update_add' := fun {inst} u a x y => by
      obtain rfl : inst = instDecidableEqFin k := Subsingleton.elim _ _
      have hx := ord (update u a x); have hy := ord (update u a y)
      rw [up] at hx hy
      rw [up, up, up]
      exact h.addR V _ a _ _ hx hy
    map_update_smul' := fun {inst} u a c x => by
      obtain rfl : inst = instDecidableEqFin k := Subsingleton.elim _ _
      have hx := ord (update u a x)
      rw [up] at hx
      rw [up, up]
      exact h.smulR V _ a c _ hx }

theorem ball_comp {x₀ x : Fin k → E4} {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) (hs : ball x ε ⊆ ball x₀ r) (j : Fin k) :
    ball (x j) ε ⊆ ball (x₀ j) r := fun z hz => by
  have m : update x j z ∈ ball x ε := by
    rw [ball_pi _ hε]; intro i _
    by_cases e : i = j
    · subst e; rwa [update_self]
    · rw [update_of_ne e]; exact mem_ball_self hε
  have := hs m
  rw [ball_pi _ hr] at this
  simpa using this j trivial

/-- A continuous function with zero integrals against all tests close to an ordered point is zero there. -/
theorem zero_at {x : Fin k → E4} (hx : x ∈ Later (k := k)) {ε : ℝ} (hε : 0 < ε) {g : (Fin k → E4) → ℂ} (hg : Continuous g)
    (h : ∀ f : Fin k → Test, Sp f → In x ε f → ∫ z : Fin k → E4, g z * ∏ j, f j (z j) = 0) : g x = 0 :=
  zero_local (later_inj hx) hε hg.continuousOn fun f sf hf => h f sf fun j => (hf j).trans ball_subset_closedBall

theorem dens {g : (Fin k → E4) → ℂ} (hg : Continuous g) {f : Fin k → Test} (hf : Sp f) : Integrable fun x : Fin k → E4 => g x * ∏ j, f j (x j) :=
  dens_int' hg.continuousOn hf (Set.subset_univ _)

end Glue

open Glue in
theorem glueLater : GlueLater := by
  classical
  intro k T hT loc
  -- local kernels with radii for which all tests are ordered
  have loc' : ∀ V, ∀ y ∈ Later (k := k), ∃ r > 0, ∃ g : (Fin k → E4) → ℂ, ContDiff ℝ ∞ g ∧ (∀ f, In y r f → TimeOrdered f) ∧ ball y r ⊆ Later ∧
      ∀ f, In y r f → T V f = ∫ x : Fin k → E4, g x * ∏ j, f j (x j) := fun V y hy => by
    obtain ⟨r, hr, g, hg, e⟩ := loc V y hy
    obtain ⟨r', hr', a⟩ := exists_apart hy
    refine ⟨min r r', lt_min hr hr', g, hg, fun f hf => (hf.mono (min_le_right _ _)).ordered a, fun x hx i j l => ?_,
      fun f hf => e f (hf.mono (min_le_left _ _))⟩
    rw [ball_pi _ (lt_min hr hr')] at hx
    have m : ∀ i, x i ∈ closedBall (y i) r' := fun i => ball_subset_closedBall (ball_subset_ball (min_le_right _ _) (hx i trivial))
    exact a i j l _ (m i) _ (m j)
  choose! r hr g hg ord later rep using loc'
  have cg : ∀ V, ∀ y ∈ Later (k := k), Continuous (g V y) := fun V y hy => (hg V y hy).continuous
  let K : Kern k := fun x => if hx : x ∈ Later (k := k) then
    { toFun := fun V => g V x x
      map_update_add' := fun {inst} V i u v => by
        obtain rfl : inst = instDecidableEqFin k := Subsingleton.elim _ _
        set A := update V i (u + v); set B := update V i u; set C := update V i v
        have p : 0 < min (r A x) (min (r B x) (r C x)) := lt_min (hr A x hx) (lt_min (hr B x hx) (hr C x hx))
        have z := zero_at hx p (g := fun z => g A x z - (g B x z + g C x z)) ((cg A x hx).sub ((cg B x hx).add (cg C x hx))) fun f sf hf => by
          have a := hf.mono (min_le_left _ _)
          have b := hf.mono ((min_le_right _ _).trans (min_le_left _ _))
          have c := hf.mono ((min_le_right _ _).trans (min_le_right _ _))
          simp only [sub_mul, add_mul]
          have bc : Integrable fun z : Fin k → E4 => g B x z * ∏ j, f j (z j) + g C x z * ∏ j, f j (z j) :=
            (dens (cg B x hx) sf).add (dens (cg C x hx) sf)
          rw [integral_sub (dens (cg A x hx) sf) bc, integral_add (dens (cg B x hx) sf) (dens (cg C x hx) sf),
            ← rep A x hx f a, ← rep B x hx f b, ← rep C x hx f c, hT.addL V f i u v (ord A x hx f a), sub_self]
        exact sub_eq_zero.1 z
      map_update_smul' := fun {inst} V a c u => by
        obtain rfl : inst = instDecidableEqFin k := Subsingleton.elim _ _
        set A := update V a (c • u); set B := update V a u
        have z := zero_at hx (lt_min (hr A x hx) (hr B x hx)) (g := fun z => g A x z - c * g B x z)
          ((cg A x hx).sub (continuous_const.mul (cg B x hx)))
          fun f sf hf => by
            have p := hf.mono (min_le_left _ _)
            have q := hf.mono (min_le_right _ _)
            simp only [sub_mul, mul_assoc]
            rw [integral_sub (dens (cg A x hx) sf) ((dens (cg B x hx) sf).const_mul c), integral_const_mul,
              ← rep A x hx f p, ← rep B x hx f q, hT.smulL V f a c u (ord A x hx f p), sub_self]
        exact sub_eq_zero.1 z } else 0
  have Kx : ∀ V, ∀ x ∈ Later (k := k), K x V = g V x x := fun V x hx => by simp only [K, dif_pos hx]; rfl
  -- the local kernels agree with K
  have Ke : ∀ V, ∀ y ∈ Later (k := k), ∀ x ∈ ball y (r V y), K x V = g V y x := fun V y hy x hx => by
    have lx := later V y hy hx
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 isOpen_ball x hx
    rw [Kx V x lx]
    refine sub_eq_zero.1 (zero_at lx (lt_min (half_pos hε) (hr V x lx)) (g := fun z => g V x z - g V y z)
      ((cg V x lx).sub (cg V y hy)) fun f sf hf => ?_)
    have p : In y (r V y) f := fun j => (hf j).trans <| (closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hε))).trans <|
      (ball_comp (hr V y hy) hε hb j).trans ball_subset_closedBall
    simp only [sub_mul]
    rw [integral_sub (dens (cg V x lx) sf) (dens (cg V y hy) sf), ← rep V x lx f (hf.mono (min_le_right _ _)), ← rep V y hy f p, sub_self]
  have smooth : ∀ V, ContDiffOn ℝ ∞ (fun x => K x V) Later := fun V x hx => by
    refine ((hg V x hx).contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [ball_mem_nhds x (hr V x hx)] with y hy
    exact Ke V x hx y hy
  refine ⟨K, smooth, fun V f hf => ?_⟩
  -- one size for the whole support
  have sf := sp_of_ordered hf
  have bl : ∀ x ∈ box f, x ∈ Later (k := k) := fun x hx a b l => hf.2 a b l _ (hx a trivial) _ (hx b trivial)
  obtain ⟨δ, hδ, leb⟩ := lebesgue_number_lemma_of_metric (s := box f)
    (c := fun x₀ : {x : Fin k → E4 // x ∈ Later (k := k)} => ball x₀.1 (r V x₀.1)) (box_compact sf)
    (fun _ => isOpen_ball) fun x hx => Set.mem_iUnion.2 ⟨⟨x, bl x hx⟩, mem_ball_self (hr V x (bl x hx))⟩
  obtain ⟨t, u, hu, su⟩ := exists_pieces hf.1 (half_pos hδ)
  have oc : ∀ c : Fin k → t, TimeOrdered fun j => u j (c j) := fun c => ordered_mono hf fun j x hx => (su j _ hx).1
  have bc : ∀ c : Fin k → t, box (fun j => u j (c j)) ⊆ Later := fun c x hx => bl x fun j _ => (su j _ (hx j trivial)).1
  have di : ∀ c : Fin k → t, Integrable fun x : Fin k → E4 => K x V * ∏ j, u j (c j) (x j) := fun c =>
    dens_int' (smooth V).continuousOn (sp_of_ordered (oc c)) (bc c)
  let w : (j : Fin k) → t → van (tsupport (f j)) := fun j c => ⟨u j c, mem_van fun x hx => (su j c hx).1⟩
  have each : ∀ c : Fin k → t, T V (fun j => u j (c j)) = ∫ x : Fin k → E4, K x V * ∏ j, u j (c j) (x j) := fun c => by
    by_cases z : ∃ j, u j (c j) = 0
    · obtain ⟨j, hj⟩ := z
      have l : T V (fun j => u j (c j)) = 0 := (rest hT V hf).map_coord_zero (m := fun j => w j (c j)) j (Subtype.ext hj)
      have : ∀ x : Fin k → E4, K x V * ∏ j, u j (c j) (x j) = 0 := fun x => by
        rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj]; rfl), mul_zero]
      rw [l]; simp [this]
    · push_neg at z
      have ne : ∀ j, ∃ y, y ∈ tsupport (u j (c j)) := fun j => by
        by_contra q
        exact z j (by ext y; exact image_eq_zero_of_nmem_tsupport fun h => q ⟨y, h⟩)
      choose y hy using ne
      obtain ⟨⟨x₀, h₀⟩, sub⟩ := leb y fun j _ => (su j _ (hy j)).1
      have inside : ∀ j, tsupport (u j (c j)) ⊆ ball (x₀ j) (r V x₀) := fun j q hq => by
        refine ball_comp (hr V x₀ h₀) hδ sub j ?_
        have a := (su j _ hq).2; have b := (su j _ (hy j)).2
        rw [mem_ball] at a b ⊢
        linarith [dist_triangle_right q (y j) (c j).1]
      rw [rep V x₀ h₀ _ fun j => (inside j).trans ball_subset_closedBall]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      beta_reduce
      by_cases hx : x ∈ box fun j => u j (c j)
      · rw [Ke V x₀ h₀ x (near_box (hr V x₀ h₀) inside hx)]
      · rw [prod_out hx, mul_zero, mul_zero]
  have fw : (fun j => ((∑ c, w j c : van (tsupport (f j))) : Test)) = f := by
    funext j
    exact (AddSubmonoidClass.coe_finset_sum _ _).trans (hu j).symm
  have ts : T V f = ∑ c : Fin k → t, T V fun j => u j (c j) := by
    have := (rest hT V hf).map_sum w
    change T V (fun j => ((∑ c, w j c : van (tsupport (f j))) : Test)) = _ at this
    rwa [fw] at this
  rw [ts, Finset.sum_congr rfl fun c _ => each c, ← integral_finset_sum _ fun c _ => di c]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  rw [← Finset.mul_sum]
  congr 1
  have e : ∀ j, f j (x j) = ∑ c, u j c (x j) := fun j => by
    conv_lhs => rw [hu j]
    change (∑ c, u j c).toFun (x j) = _
    induction (Finset.univ : Finset t) using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
  simp only [e, Finset.prod_univ_sum, Fintype.piFinset_univ]

example : GlueLater := glueLater

end Recon.Smooth
