import Recon.Stmt.DilationNodes
import Recon.Proof.KernelInsert

/-!
# D7: from the point `0` to a smeared field

Only the point `y` of the field `u` is written as an integral. For each `y` the integrands agree:
they are limits of words with `u` near `y`, and these words are moved by `-y`.
-/

noncomputable section

open scoped Topology SchwartzMap
open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap LatticeGap.Xi Function
open LatticeDag LatticeDag.Xi LatticeDag.RingSplit LatticeDag.Decay LatticeDag.WardLabels

namespace Recon.Flow.Smear

open Recon.Regular

variable {T : Theory}

/-- One field at a point beside a word, with an integrable density. -/
theorem one {K : Ker T.L} {ω : Word T.L → ℂ} (cl : Clauses T K) (rep : Rep K ω) (l : Word T.L) (sl : SepA (tests l)) : ∃ a : E4 → T.L → ℂ,
    (∀ U (h : Test), SepA (h :: tests l) → Integrable (fun x : E4 => a x U * h x) ∧ ω ((U, h) :: l) = ∫ x : E4, a x U * h x) ∧
    ∀ x, (∀ f ∈ tests l, x ∉ tsupport f) → ∀ U, ∀ e : ℕ → Test, ShrinksTo x e → Tendsto (fun j => ω ((U, e j) :: l)) atTop (𝓝 (a x U)) := by
  obtain ⟨G, G1, -, G3, G4⟩ := point_insert T K ω cl rep 1 l sl
  refine ⟨fun x U => G (fun _ => x) fun _ => U, fun U h s => ⟨?_, ?_⟩, fun x hx U e he => ?_⟩
  · have c : ContinuousOn (fun x : E4 => G (fun _ => x) fun _ => U) (tsupport h) :=
      (G1 fun _ => U).comp (f := fun x : E4 => fun _ : Fin 1 => x) (by fun_prop) fun x hx =>
        ⟨injective_of_subsingleton _, fun _ f hf => Set.disjoint_left.1 ((List.pairwise_cons.1 s.2).1 f hf) hx⟩
    refine (integrableOn_iff_integrable_of_support_subset (s := tsupport h) fun x hx => subset_tsupport _ (right_ne_zero_of_mul hx)).1 ?_
    exact (c.mul h.continuous.continuousOn).integrableOn_compact (s.1 h List.mem_cons_self).isCompact
  · have k := G3 (fun _ => U) (fun _ => h) (by simpa [List.ofFn_succ, tests] using s)
    simp only [List.ofFn_succ, List.ofFn_zero, List.cons_append, List.nil_append, Finset.univ_unique, Finset.prod_singleton] at k
    rw [k, ← (volume_preserving_funUnique (Fin 1) E4).integral_comp' (g := fun x => G (fun _ => x) (fun _ => U) * h x)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have : (fun _ : Fin 1 => x 0) = x := by funext i; fin_cases i; rfl
    change G x _ * _ = G (fun _ => x 0) _ * _
    rw [this]; rfl
  · simpa [List.ofFn_succ] using G4 (fun _ => x) ⟨injective_of_subsingleton _, fun _ => hx⟩ (fun _ => U) (fun _ => e) fun _ => he

/-- `x ↦ f (x + y)`. -/
def sh (y : E4) (f : Test) : Test := f.compSubConstCLM ℂ (-y)

theorem sh_apply (y : E4) (f : Test) (x : E4) : sh y f x = f (x + y) := by simp [sh]

theorem sh_fun (y : E4) (f : Test) : (sh y f : E4 → ℂ) = f ∘ fun x => x + y := funext (sh_apply y f)

theorem sh_supp (y : E4) (f : Test) {x : E4} (h : x ∈ tsupport (sh y f)) : x + y ∈ tsupport f := by
  rw [sh_fun] at h; exact FieldNodes.tsupport_preimage f (u := fun x : E4 => x + y) (by fun_prop) h

theorem sh_cpt (y : E4) {f : Test} (h : HasCompactSupport f) : HasCompactSupport (sh y f) := by
  rw [sh_fun]; exact h.comp_homeomorph (Homeomorph.addRight y)

theorem sh_disj (y : E4) {f g : Test} (h : Disjoint (tsupport f) (tsupport g)) : Disjoint (tsupport (sh y f)) (tsupport (sh y g)) :=
  Set.disjoint_left.2 fun _ p q => Set.disjoint_left.1 h (sh_supp y f p) (sh_supp y g q)

theorem sh_sep (y : E4) {l : List Test} (s : SepA l) : SepA (l.map (sh y)) := by
  refine ⟨fun f hf => ?_, List.pairwise_map.2 (s.2.imp fun {f g} d => sh_disj y d)⟩
  obtain ⟨f', hf', rfl⟩ := List.mem_map.1 hf; exact sh_cpt y (s.1 f' hf')

theorem sh_shrinks {y : E4} {e : ℕ → Test} (he : ShrinksTo y e) : ShrinksTo 0 fun j => sh y (e j) := fun n => by
  obtain ⟨p, q, r⟩ := he n
  refine ⟨fun x => by rw [sh_apply]; exact p _, ?_, fun x hx => ?_⟩
  · rw [← q, sh_fun]; exact integral_add_right_eq_self (fun x => e n x) y
  · have := r (sh_supp y _ hx); simpa [dist_eq_norm] using this

theorem sh_partial (y : E4) (μ : Fin 4) (F : Test) (x : E4) : partialT μ (sh y F) x = partialT μ F (x + y) := by
  rw [partial_apply, partial_apply, sh_fun]
  change fderiv ℝ (fun x => F (x + y)) x _ = _
  rw [fderiv_comp_add_right]

/-- `(x_ν - y_ν) k(x)`. -/
def rel (y : E4) (ν : Fin 4) (k : Test) : Test := xT ν k + (-(y ν : ℂ)) • k

theorem rel_apply (y : E4) (ν : Fin 4) (k : Test) (x : E4) : rel y ν k x = (x ν - y ν : ℂ) * k x := by
  change xT ν k x + (-(y ν : ℂ)) * k x = _
  rw [xT_apply]; ring

theorem rel_supp (y : E4) (ν : Fin 4) (k : Test) : tsupport (rel y ν k) ⊆ tsupport k :=
  closure_mono fun x hx z => hx (by rw [rel_apply, z, mul_zero])

theorem split (y : E4) (ν : Fin 4) (k : Test) : xT ν k = (y ν : ℂ) • k + rel y ν k := by unfold rel; module

theorem sep_mid {f g g' : Test} {l : List Test} (s : SepA (f :: g :: l)) (h : tsupport g' ⊆ tsupport g) : SepA (f :: g' :: l) :=
  sepA_perm (List.Perm.swap _ _ _) (sep_sub h (sepA_perm (List.Perm.swap _ _ _) s))

/-- The words with `u` close to `y`. -/
theorem near {ω : Word T.L → ℂ} (L : Local T ω) (ward : ∀ ν, Ward T ω (fun μ => T.Θ μ ν) (T.der ν))
    {u v : T.L} (pu : T.par u = u) {e h F : Test} (y : E4)
    (s : SepA [e, h]) (c : Cut e F) (d : Disjoint (tsupport F) (tsupport h)) :
    ∑ μ, ∑ ν, ω [(u, e), (T.Θ μ ν, xT ν (partialT μ F)), (v, h)] =
      ∑ ν, (y ν : ℂ) * ω [(T.der ν u, e), (v, h)] + Fl T ω [(v, sh y h)] (sh y F) u (sh y e) := by
  have d' : ∀ f ∈ tests [(v, h)], Disjoint (tsupport F) (tsupport f) := by simpa [tests] using d
  have s3 (μ) : SepA [e, partialT μ F, h] := sepA_perm (List.Perm.swap _ _ _) (sep_flux (l := [h]) s c (by simpa using d) μ)
  have t (μ ν) : ω [(u, e), (T.Θ μ ν, xT ν (partialT μ F)), (v, h)] =
      (y ν : ℂ) * ω [(T.Θ μ ν, partialT μ F), (u, e), (v, h)] + ω [(u, sh y e), (T.Θ μ ν, xT ν (partialT μ (sh y F))), (v, sh y h)] := by
    have a := L.rules.test [(u, e)] [(v, h)] (T.Θ μ ν) (y ν) (partialT μ F) (rel y ν (partialT μ F)) (s3 μ) (sep_mid (s3 μ) (rel_supp _ _ _))
    have b := L.rules.even [] [(v, h)] u (T.Θ μ ν) e (partialT μ F) (s3 μ) pu
    simp only [List.nil_append, List.cons_append] at a b
    have q : xT ν (partialT μ (sh y F)) = sh y (rel y ν (partialT μ F)) := by
      ext x; rw [xT_apply, sh_partial, sh_apply, rel_apply]; simp
    have sr := sep_mid (s3 μ) (rel_supp y ν (partialT μ F))
    have m (f : Test) (x : E4) : sh y f (x + -y) = f x := by rw [sh_apply, neg_add_cancel_right]
    rw [split y, a, b, q]
    congr 1
    exact (L.rules.translate (-y) [(u, e), (T.Θ μ ν, rel y ν (partialT μ F)), (v, h)]
      [(u, sh y e), (T.Θ μ ν, sh y (rel y ν (partialT μ F))), (v, sh y h)]
      (.cons ⟨rfl, m _⟩ (.cons ⟨rfl, m _⟩ (.cons ⟨rfl, m _⟩ .nil))) sr (sh_sep y sr)).symm
  simp only [t, Finset.sum_add_distrib, Fl]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [← Finset.mul_sum, ward ν u e F [(v, h)] s c.1 c.2 d']

end Smear

open Smear Recon.Regular

/-- **D7.** -/
theorem smearedAct : SmearedAct := by
  intro T K ω cl rep L ward u W pu var v g h F s c d
  have sh1 : SepA (tests [(v, h)]) := (WardLabels.sepA_cons.1 s).2.2
  obtain ⟨-, O, hO, sO, one'⟩ := id c
  have s3 (μ ν) : SepA [g, xT ν (partialT μ F), h] :=
    sep_mid (sepA_perm (List.Perm.swap _ _ _) (sep_flux (l := [h]) s c (by simpa using d) μ)) (xT_support _ _)
  have sk (μ ν) : SepA (tests [(T.Θ μ ν, xT ν (partialT μ F)), (v, h)]) := (WardLabels.sepA_cons.1 (s3 μ ν)).2.2
  choose a a1 a2 using fun μ ν => Smear.one cl rep _ (sk μ ν)
  obtain ⟨b, b1, b2⟩ := Smear.one cl rep _ sh1
  -- the densities at the points of `g`
  have key (y : E4) (hy : y ∈ tsupport g) : ∑ μ, ∑ ν, a μ ν y u = ∑ ν, (y ν : ℂ) * b y (T.der ν u) + b y W := by
    obtain ⟨e, he⟩ := exists_shrinks y
    have yh : y ∉ tsupport h := Set.disjoint_left.1 (sepA_two.1 s).2.2 hy
    have fr : ∀ f ∈ tests [(v, h)], y ∉ tsupport f := by simpa [tests] using yh
    have fr3 (μ ν) : ∀ f ∈ tests [(T.Θ μ ν, xT ν (partialT μ F)), (v, h)], y ∉ tsupport f := fun f hf =>
      Set.disjoint_left.1 ((WardLabels.sepA_cons.1 (s3 μ ν)).2.1 f hf) hy
    have l1 := tendsto_finset_sum Finset.univ fun μ _ => tendsto_finset_sum Finset.univ fun ν _ => a2 μ ν y (fr3 μ ν) u e he
    have good : Good [(v, sh y h)] := ⟨sh_sep y sh1, by
      simp only [tests, List.map_cons, List.map_nil, List.mem_singleton, forall_eq]
      exact fun k => yh (by simpa using sh_supp y h k)⟩
    have hole : Hole [(v, sh y h)] (sh y F) := ⟨sh_cpt y c.1, by
      have : ∀ᶠ x in 𝓝 (0 : E4), x + y ∈ O := (continuous_add_right y).continuousAt.eventually_mem (hO.mem_nhds (by simpa using sO hy))
      filter_upwards [this] with x hx; rw [sh_apply, one' _ hx], by simpa [tests] using sh_disj y d⟩
    have l2 := (tendsto_finset_sum Finset.univ fun ν _ => (b2 y fr (T.der ν u) e he).const_mul (y ν : ℂ)).add
      ((var v (sh y h) (sh y F) good hole _ (sh_shrinks he)).add (b2 y fr W e he))
    rw [zero_add] at l2
    refine tendsto_nhds_unique l1 (l2.congr' ?_)
    filter_upwards [sep_one sh1 he fr, small_supp he (hO.mem_nhds (sO hy))] with j sj oj
    have m (f : Test) (x : E4) : sh y f (x + -y) = f x := by rw [sh_apply, neg_add_cancel_right]
    have tr := L.rules.translate (-y) [(W, e j), (v, h)] [(W, sh y (e j)), (v, sh y h)] (.cons ⟨rfl, m _⟩ (.cons ⟨rfl, m _⟩ .nil)) sj (sh_sep y sj)
    rw [near L ward pu y sj ⟨c.1, O, hO, oj, one'⟩ d, tr]; ring
  -- integration over `y`
  have sx (ν) : SepA (xT ν g :: tests [(v, h)]) := sep_sub (xT_support ν g) s
  have e1 (μ ν) : ω [(T.Θ μ ν, xT ν (partialT μ F)), (u, g), (v, h)] = ∫ y : E4, a μ ν y u * g y := by
    rw [← (a1 μ ν u g (s3 μ ν)).2]
    exact (L.rules.even [] [(v, h)] u (T.Θ μ ν) g _ (s3 μ ν) pu).symm
  have e2 (ν) : -ω [(u, partialT ν (xT ν g)), (v, h)] = ∫ y : E4, b y (T.der ν u) * xT ν g y := by
    rw [← (b1 _ _ (sx ν)).2, w_der L ν (sx ν)]
  simp only [← Finset.sum_neg_distrib, e1, e2]
  rw [(b1 W g s).2, ← integral_finset_sum _ fun ν _ => (b1 _ _ (sx ν)).1,
    ← integral_add (integrable_finset_sum _ fun ν _ => (b1 _ _ (sx ν)).1) (b1 W g s).1]
  simp only [← integral_finset_sum _ fun ν _ => (a1 _ ν u g (s3 _ ν)).1]
  rw [← integral_finset_sum _ fun μ _ => integrable_finset_sum _ fun ν _ => (a1 μ ν u g (s3 μ ν)).1]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  beta_reduce
  by_cases hy : y ∈ tsupport g
  · simp only [← Finset.sum_mul, key y hy, xT_apply]
    rw [add_mul, Finset.sum_mul]
    exact congrArg (· + _) (Finset.sum_congr rfl fun ν _ => by ring)
  · simp [xT_apply, image_eq_zero_of_nmem_tsupport hy]

example : SmearedAct := smearedAct

end Recon.Flow
