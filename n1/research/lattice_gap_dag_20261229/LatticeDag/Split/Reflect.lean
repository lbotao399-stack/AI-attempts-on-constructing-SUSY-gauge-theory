import LatticeDag.Split.Descend
import LatticeDag.FreeLevel

/-!
# The reflection of the point functions at all different points

`FieldNodes.ReflectionClauses.real` is the reflection for words that are ordered in time. `points_reflected` is the same statement for the functions `G` at all pairwise different points:
at ordered times it is `real`; the exchange of neighbours gives all orders; different times are dense and `G` is smooth.
`reflect_word` is the form for words of a reconstructed theory with separated supports. There is no lattice and no leaf here.
-/

noncomputable section

open scoped ComplexConjugate Topology ContDiff
open MeasureTheory Filter Function GoT LatticeGap LatticeGap.Xi LatticeDag.FieldNodes LatticeDag.Xi

namespace LatticeDag.Split

variable {S : Schwinger} {G : Points} {o : Ops}

/-! ## Exchange of neighbours, for labels that are even or odd modulo null labels -/

section
variable (pt : PointClauses S G o)
include pt

theorem swap_even {k : ℕ} {i j : Fin k} (ij : i.val + 1 = j.val) (V : Fin k → Label) {x : Fin k → E4} (hx : Injective x) (e : o.par (V i) - V i ∈ null G) :
    G k (x ∘ Equiv.swap i j) (V ∘ Equiv.swap i j) = G k x V := by
  let W : Fin k → Label := update V i ((1 / 2 : ℂ) • (V i + o.par (V i)))
  have h : ∀ a, V a - W a ∈ null G := fun a => by
    by_cases q : a = i
    · subst q
      have : V a - W a = (-(1 / 2) : ℂ) • (o.par (V a) - V a) := by simp only [W, update_self]; module
      rw [this]; exact Submodule.smul_mem _ _ e
    · simp only [W, update_of_ne q, sub_self]; exact zero_mem _
  rw [congr_null hx V W h, congr_null (hx.comp (Equiv.swap i j).injective) (V ∘ Equiv.swap i j) (W ∘ Equiv.swap i j) fun a => h _]
  exact pt.even k i j ij W x hx (by simp only [W, update_self, map_smul, map_add, opar_opar]; rw [add_comm])

theorem swap_odd {k : ℕ} {i j : Fin k} (ij : i.val + 1 = j.val) (V : Fin k → Label) {x : Fin k → E4} (hx : Injective x) (e : o.par (V i) + V i ∈ null G)
    (e' : o.par (V j) + V j ∈ null G) : G k (x ∘ Equiv.swap i j) (V ∘ Equiv.swap i j) = -G k x V := by
  let W : Fin k → Label := fun a => if a = i ∨ a = j then (1 / 2 : ℂ) • (V a - o.par (V a)) else V a
  have h : ∀ a, V a - W a ∈ null G := fun a => by
    by_cases q : a = i ∨ a = j
    · have : V a - W a = (1 / 2 : ℂ) • (o.par (V a) + V a) := by simp only [W, if_pos q]; module
      rw [this]; refine Submodule.smul_mem _ _ ?_
      rcases q with rfl | rfl
      · exact e
      · exact e'
    · simp only [W, if_neg q, sub_self]; exact zero_mem _
  have p : ∀ a, a = i ∨ a = j → o.par (W a) = -W a := fun a q => by
    simp only [W, if_pos q, map_smul, map_sub, opar_opar]; module
  rw [congr_null hx V W h, congr_null (hx.comp (Equiv.swap i j).injective) (V ∘ Equiv.swap i j) (W ∘ Equiv.swap i j) fun a => h _]
  exact pt.odd k i j ij W x hx (p i (.inl rfl)) (p j (.inr rfl))

end

/-! ## A function that is zero at ordered times is zero -/

/-- A function of points and labels, additive in the labels and continuous, whose zeros are stable under the exchange of neighbours. If it is zero at ordered times, it is zero.
The proof is that of `FieldNodes.null_of_ordered`. -/
theorem zero_of_times {k : ℕ} {D : (Fin k → E4) → (Fin k → Label) → ℂ} (cont : ∀ V, ContinuousOn (fun x => D x V) {x | Injective x})
    (add : ∀ x V a b c, D x (update V a (b + c)) = D x (update V a b) + D x (update V a c))
    (swap : ∀ i j : Fin k, i.val + 1 = j.val → ∀ V x, (∀ a, Hom o (V a)) → Injective x → (D (x ∘ Equiv.swap i j) (V ∘ Equiv.swap i j) = 0 ↔ D x V = 0))
    (ord : ∀ V x, (∀ a b, a < b → x a 0 < x b 0) → D x V = 0) (V : Fin k → Label) {x : Fin k → E4} (hx : Injective x) : D x V = 0 := by
  have perm (σ : Equiv.Perm (Fin k)) : ∀ {V : Fin k → Label} {x : Fin k → E4}, (∀ a, Hom o (V a)) → Injective x → (D (x ∘ σ) (V ∘ σ) = 0 ↔ D x V = 0) := by
    rcases k with _ | n
    · intro V x _ _; rw [Subsingleton.elim (x ∘ σ) x, Subsingleton.elim (V ∘ σ) V]
    · have m : σ ∈ Submonoid.closure (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
        rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
      induction m using Submonoid.closure_induction with
      | mem σ hσ => obtain ⟨i, rfl⟩ := hσ; intro V x hV hx; exact swap i.castSucc i.succ (by simp) V x hV hx
      | one => intro V x _ _; rfl
      | mul σ τ _ _ hσ hτ =>
        intro V x hV hx
        exact (hτ (V := V ∘ σ) (x := x ∘ σ) (fun a => hV _) (hx.comp σ.injective)).trans (hσ hV hx)
  -- different times, homogeneous labels
  have s1 (V : Fin k → Label) (x : Fin k → E4) (hom : ∀ a, Hom o (V a)) (hx : Injective fun a => x a 0) : D x V = 0 := by
    let σ := Tuple.sort fun a => x a 0
    have mono : StrictMono ((fun a => x a 0) ∘ σ) := (Tuple.monotone_sort fun a => x a 0).strictMono_of_injective (hx.comp σ.injective)
    exact (perm σ hom fun a b e => hx (by simp only [e])).mp (ord _ _ fun a b l => mono l)
  -- all labels
  have s2 (x : Fin k → E4) (hx : Injective fun a => x a 0) (s : Finset (Fin k)) : ∀ V : Fin k → Label, (∀ a ∉ s, Hom o (V a)) → D x V = 0 := by
    induction s using Finset.induction_on with
    | empty => exact fun V hom => s1 V x (fun a => hom a (Finset.not_mem_empty a)) hx
    | insert a s _ ih =>
      intro V hom
      have part (W : Label) (hW : Hom o W) : D x (update V a W) = 0 := ih _ fun b hb => by
        by_cases e : b = a
        · subst e; rw [update_self]; exact hW
        · rw [update_of_ne e]; exact hom b fun m => (Finset.mem_insert.mp m).elim e hb
      have split : V = update V a ((1 / 2 : ℂ) • (V a + o.par (V a)) + (1 / 2 : ℂ) • (V a - o.par (V a))) := by
        rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ, smul_smul]; norm_num
      rw [split, add, part, part, add_zero]
      · right; rw [map_smul, map_sub, opar_opar, ← smul_neg, neg_sub]
      · left; rw [map_smul, map_add, opar_opar, add_comm]
  -- all points
  let y (t : ℝ) : Fin k → E4 := fun a => x a + (t * a.val) • e0
  have y0 : y 0 = x := by funext a; simp [y]
  have yc : Continuous y := by fun_prop
  have c : ContinuousAt (fun x => D x V) x := (cont V).continuousAt ((injective_open k).mem_nhds hx)
  have lim : Tendsto (fun t => D (y t) V) (𝓝[>] 0) (𝓝 (D x V)) := by
    have c' : ContinuousAt (fun x => D x V) (y 0) := by rw [y0]; exact c
    have := (c'.comp (f := y) yc.continuousAt).tendsto
    simp only [Function.comp, y0] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique lim (tendsto_const_nhds.congr' ?_)
  have time (t a) : y t a 0 = x a 0 + t * a.val := by simp [y, e0]
  have ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a b : Fin k, a ≠ b → y t a 0 ≠ y t b 0 := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    by_cases ab : a = b
    · exact Eventually.of_forall fun _ h => absurd ab h
    by_cases e : x a 0 = x b 0
    · filter_upwards [self_mem_nhdsWithin] with t ht _
      rw [time, time, e]
      intro q
      have := mul_left_cancel₀ (ne_of_gt ht) (add_left_cancel q)
      exact ab (Fin.ext (by exact_mod_cast this))
    · have : ContinuousAt (fun t : ℝ => (x a 0 + t * a.val) - (x b 0 + t * b.val)) 0 := by fun_prop
      have := this.eventually_ne (by simpa using sub_ne_zero.mpr e)
      filter_upwards [nhdsWithin_le_nhds this] with t ht _
      rw [time, time]
      exact sub_ne_zero.mp ht
  filter_upwards [ev] with t ht
  exact (s2 (y t) (fun a b e => by_contra fun n => ht a b n e) Finset.univ V fun a ha => absurd (Finset.mem_univ a) ha).symm

/-! ## The change of variables -/

/-- The reflection of an integral of `k` points, in the reversed order. -/
theorem integral_reflected {k : ℕ} (g : (Fin k → E4) → ℂ) : ∫ x : Fin k → E4, g (fun j => FieldNodes.flip (x j.rev)) = ∫ x : Fin k → E4, g x := by
  have iso : Isometry FieldNodes.flip := by
    refine Isometry.of_dist_eq fun x y => ?_
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    congr 1
    refine Finset.sum_congr rfl fun μ _ => ?_
    by_cases h : μ = 0
    · subst h
      rw [flip_zero, flip_zero, dist_neg_neg]
    · simp [FieldNodes.flip, e0, h]
  let R : E4 ≃ₗᵢ[ℝ] E4 := ⟨FieldNodes.flipE.toLinearEquiv, fun x => by
    have := iso.dist_eq x 0
    have z : FieldNodes.flip (0 : E4) = 0 := by simp [FieldNodes.flip]
    rw [z, dist_zero_right, dist_zero_right] at this; exact this⟩
  have m1 : MeasurePreserving (fun (x : Fin k → E4) j => R (x j)) volume volume := volume_preserving_pi fun _ => R.measurePreserving
  let E : (Fin k → E4) ≃ᵐ (Fin k → E4) := MeasurableEquiv.piCongrRight fun _ => R.toHomeomorph.toMeasurableEquiv
  have m1' : MeasurePreserving E volume volume := m1
  have m2 := volume_measurePreserving_piCongrLeft (fun _ : Fin k => E4) Fin.revPerm
  rw [← m1'.integral_comp' (g := g), ← m2.integral_comp' (g := fun x => g (E x))]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  congr 1
  funext j
  change _ = FieldNodes.flip (Equiv.piCongrLeft (fun _ : Fin k => E4) Fin.revPerm x j)
  refine congrArg FieldNodes.flip ?_
  have := Equiv.piCongrLeft_apply_apply (fun _ : Fin k => E4) Fin.revPerm x j.rev
  simp only [Fin.revPerm_apply, Fin.rev_rev] at this
  exact this.symm

/-! ## The reflection -/

/-- **Reflection of the point functions at all pairwise different points**, not only at ordered times.
[OA overlap_schedule_symmetry_dec26.md, §9 (b): the reflection `Θ` of the functional maps `Ō(V;g)` to `Ō(θV;ḡ∘θ)`] -/
theorem points_reflected (pt : PointClauses S G o) (rot : RotationClauses G o) (rf : ReflectionClauses S G o) {k : ℕ} (V : Fin k → Label) {x : Fin k → E4}
    (hx : Injective x) : G k (fun j => FieldNodes.flip (x j.rev)) (fun j => o.star (V j.rev)) = conj (G k x V) := by
  have finj : Injective FieldNodes.flip := fun a b e => by rw [← FieldNodes.flip_flip a, e, FieldNodes.flip_flip]
  have rinj {x : Fin k → E4} (hx : Injective x) : Injective fun j : Fin k => FieldNodes.flip (x j.rev) := fun a b e => Fin.rev_injective (hx (finj e))
  have fc : Continuous fun (x : Fin k → E4) (j : Fin k) => FieldNodes.flip (x j.rev) :=
    continuous_pi fun j => FieldNodes.flip_continuous.comp (continuous_apply _)
  -- the parity of the adjoint, modulo null labels
  have sp (W : Label) : o.star (o.par W) - o.par (o.star W) ∈ null G :=
    rot.star_rot (-1) (-1) (-1) (-1) (by ext i j; fin_cases i <;> fin_cases j <;> simp) (by ext i j; fin_cases i <;> fin_cases j <;> simp) W
  refine sub_eq_zero.1 (zero_of_times (o := o) (D := fun x V => G k (fun j => FieldNodes.flip (x j.rev)) (fun j => o.star (V j.rev)) - conj (G k x V)) ?_ ?_ ?_ ?_ V hx)
  · intro V
    exact ((pt.smooth k _).continuousOn.comp fc.continuousOn fun x hx => rinj hx).sub (Complex.continuous_conj.comp_continuousOn (pt.smooth k V).continuousOn)
  · intro x V a b c
    have u (W : Label) : (fun j : Fin k => o.star (update V a W j.rev)) = update (fun j => o.star (V j.rev)) a.rev (o.star W) := by
      funext j
      by_cases e : j = a.rev
      · subst e
        have q (b : Fin k) (h : b = a) : update V a W b = W := by subst h; exact update_self ..
        rw [q _ (Fin.rev_rev a), update_self]
      · have : j.rev ≠ a := fun q => e (by rw [← q, Fin.rev_rev])
        rw [update_of_ne this, update_of_ne e]
    simp only [u, map_add, (G k _).map_update_add]
    ring
  · intro i j ij V x hom hx
    have ij' : j.rev.val + 1 = i.rev.val := by simp only [Fin.val_rev]; omega
    have sw (a : Fin k) : Equiv.swap i j a.rev = (Equiv.swap j.rev i.rev a).rev := by
      have := (Fin.revPerm.injective.swap_apply i j a.rev).symm
      simp only [Fin.revPerm_apply, Fin.rev_rev] at this
      rw [Equiv.swap_comm j.rev, ← this, Fin.rev_rev]
    let X : Fin k → E4 := fun a => FieldNodes.flip (x a.rev)
    let U : Fin k → Label := fun a => o.star (V a.rev)
    have e1 : (fun a : Fin k => FieldNodes.flip ((x ∘ Equiv.swap i j) a.rev)) = X ∘ Equiv.swap j.rev i.rev := by
      funext a; simp only [X, comp_apply, sw]
    have e2 : (fun a : Fin k => o.star ((V ∘ Equiv.swap i j) a.rev)) = U ∘ Equiv.swap j.rev i.rev := by
      funext a; simp only [U, comp_apply, sw]
    have hX : Injective X := rinj hx
    have pe (a : Fin k) (h : o.par (V a.rev) = V a.rev) : o.par (U a) - U a ∈ null G := by
      have := neg_mem (sp (V a.rev)); rw [h, neg_sub] at this; exact this
    have po (a : Fin k) (h : o.par (V a.rev) = -V a.rev) : o.par (U a) + U a ∈ null G := by
      have := neg_mem (sp (V a.rev)); rw [h, map_neg, neg_sub, sub_neg_eq_add] at this; exact this
    beta_reduce
    rw [e1, e2]
    change G k (X ∘ _) (U ∘ _) - _ = 0 ↔ G k X U - _ = 0
    rcases hom i with a | a
    · have : G k (X ∘ Equiv.swap j.rev i.rev) (U ∘ Equiv.swap j.rev i.rev) = G k X U := by
        have hs := swap_even pt ij' (U ∘ Equiv.swap j.rev i.rev) (hX.comp (Equiv.swap j.rev i.rev).injective) (by
          simp only [comp_apply, Equiv.swap_apply_left]; exact pe _ (by rw [Fin.rev_rev]; exact a))
        rw [← hs]
        simp only [comp_assoc, ← Equiv.coe_trans, Equiv.swap_swap, Equiv.coe_refl, comp_id]
      rw [this, pt.even k i j ij V x hx a]
    · rcases hom j with b | b
      · have h1 := swap_even pt ij' U hX (pe _ (by rw [Fin.rev_rev]; exact b))
        have h2 := pt.even k i j ij (V ∘ Equiv.swap i j) (x ∘ Equiv.swap i j) (hx.comp (Equiv.swap i j).injective) (by simpa using b)
        simp only [comp_assoc, ← Equiv.coe_trans, Equiv.swap_swap, Equiv.coe_refl, comp_id] at h2
        rw [h1, ← h2]
      · rw [swap_odd pt ij' U hX (po _ (by rw [Fin.rev_rev]; exact b)) (po _ (by rw [Fin.rev_rev]; exact a)), pt.odd k i j ij V x hx a b, map_neg, ← neg_sub', neg_eq_zero]
  · intro V x hx
    refine zero_of_ordered (g := fun x => G k (fun j => FieldNodes.flip (x j.rev)) (fun j => o.star (V j.rev)) - conj (G k x V)) ?_ (fun h hh => ?_) hx
    · exact ((pt.smooth k _).continuousOn.comp fc.continuousOn fun x hx => rinj hx).sub (Complex.continuous_conj.comp_continuousOn (pt.smooth k V).continuousOn)
    -- the test functions `conj h`
    let f : Fin k → Test := fun j => FieldNodes.cj (h j)
    have hf : TimeOrdered f := by
      have s (j) : tsupport (f j) ⊆ tsupport (h j) := closure_mono (Function.support_comp_subset (g := conj) (map_zero _) (h j))
      exact ⟨fun j => (hh.1 j).comp_left (g := conj) (map_zero _), fun a b l x hx y hy => hh.2 a b l x (s a hx) y (s b hy)⟩
    have hf' : TimeOrdered fun j => FieldNodes.theta (f j.rev) := FieldNodes.ordered_theta hf
    have sp1 : Sp h := sp_of_ordered hh
    -- the reflected word
    have key : S k (fun j => o.star (V j.rev)) (fun j => FieldNodes.theta (f j.rev)) = conj (S k V f) := by
      have r : Reflected o (List.ofFn fun j => (V j, f j)) (List.ofFn fun j : Fin k => (o.star (V j.rev), FieldNodes.theta (f j.rev))) := by
        unfold Reflected
        rw [List.forall₂_iff_get]
        refine ⟨by simp, fun j h1 h2 => ?_⟩
        simp only [List.length_ofFn] at h1
        have h3 : k - 1 - j < k := by omega
        have e : Fin.rev ⟨k - 1 - j, h3⟩ = ⟨j, h1⟩ := by ext; simp [Fin.val_rev]; omega
        simp only [List.get_eq_getElem, List.getElem_reverse, List.getElem_ofFn, List.length_ofFn, e]
        exact ⟨trivial, fun x => by rw [FieldNodes.theta_apply, FieldNodes.flip_flip]⟩
      have := rf.real _ _ (tuple_ordered hf) r
      rwa [val_ofFn, val_ofFn] at this
    rw [pt.kernel k _ _ hf', pt.kernel k _ _ hf, ← integral_conj, ← integral_reflected] at key
    have e1 : ∀ x : Fin k → E4, ∏ j : Fin k, FieldNodes.theta (f j.rev) (FieldNodes.flip (x j.rev)) = ∏ j, h j (x j) := fun x => by
      rw [← Equiv.prod_comp Fin.revPerm fun j => h j (x j)]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [FieldNodes.theta_apply, FieldNodes.flip_flip]
      simp only [f, FieldNodes.cj_apply, Complex.conj_conj, Fin.revPerm_apply]
    have e2 : ∀ x : Fin k → E4, conj (G k x V * ∏ j, f j (x j)) = conj (G k x V) * ∏ j, h j (x j) := fun x => by
      rw [map_mul, map_prod]; simp only [f, FieldNodes.cj_apply, Complex.conj_conj]
    simp only [e1, e2] at key
    simp only [sub_mul]
    have i1 : Integrable fun x : Fin k → E4 => G k (fun j => FieldNodes.flip (x j.rev)) (fun j => o.star (V j.rev)) * ∏ j, h j (x j) :=
      dens_int ((pt.smooth k _).continuousOn.comp fc.continuousOn fun x hx => rinj hx) sp1
    have i2 : Integrable fun x : Fin k → E4 => conj (G k x V) * ∏ j, h j (x j) :=
      dens_int (Complex.continuous_conj.comp_continuousOn (pt.smooth k V).continuousOn) sp1
    rw [integral_sub i1 i2, key, sub_self]

/-! ## Words of a reconstructed theory -/

/-- The reflected word: adjoint labels, reflected test functions, the reversed order. -/
def mirrorW {T : Theory} (w : Word T.L) : Word T.L := (w.map fun p => (T.star p.1, FieldNodes.theta p.2)).reverse

/-- **Reflection of a word with separated supports.** -/
theorem reflect_word {M : Mixture} (pt : PointClauses S G o) (rot : RotationClauses G o) (rf : ReflectionClauses S G o) (B : Built S G o M) {w : Word M.T.L}
    (hw : SepA (tests w)) : omegaOf (kernelOf G M B.onto) (mirrorW w) = conj (omegaOf (kernelOf G M B.onto) w) := by
  have r := OneMap.rep_omegaOf (kernelOf G M B.onto)
  obtain ⟨k, u, rfl⟩ : ∃ (k : ℕ) (u : Fin k → M.T.L × Test), w = List.ofFn u := ⟨_, w.get, (List.ofFn_get w).symm⟩
  have hs := (sepA_tests u).1 hw
  have e : mirrorW (List.ofFn u) = List.ofFn fun j : Fin k => (M.T.star (u j.rev).1, FieldNodes.theta (u j.rev).2) := by
    refine List.ext_getElem (by simp [mirrorW]) fun n h1 h2 => ?_
    simp only [List.length_ofFn] at h2
    have h3 : k - 1 - n < k := by omega
    have q : Fin.rev ⟨n, h2⟩ = ⟨k - 1 - n, h3⟩ := by ext; simp [Fin.val_rev]; omega
    simp only [mirrorW, List.getElem_reverse, List.getElem_map, List.getElem_ofFn, List.length_map, List.length_ofFn, q]
  have hs' : Sp fun j : Fin k => (M.T.star (u j.rev).1, FieldNodes.theta (u j.rev).2).2 :=
    ⟨fun j => FieldNodes.theta_compact (hs.1 _), fun a b n => Set.disjoint_left.2 fun x hx hy =>
      Set.disjoint_left.1 (hs.2 a.rev b.rev fun q => n (Fin.rev_injective q)) (FieldNodes.theta_supp hx) (FieldNodes.theta_supp hy)⟩
  rw [e, r k _ hs', r k _ hs, ← integral_conj, ← integral_reflected]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  have p : ∏ j : Fin k, FieldNodes.theta (u j.rev).2 (FieldNodes.flip (x j.rev)) = conj (∏ j, (u j).2 (x j)) := by
    rw [map_prod, ← Equiv.prod_comp Fin.revPerm fun j => conj ((u j).2 (x j))]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [FieldNodes.theta_apply, FieldNodes.flip_flip]; rfl
  rw [map_mul, p]
  by_cases hx : Injective x
  · congr 1
    choose V hV using fun j => B.onto (u j).1
    have hx' : Injective fun j : Fin k => FieldNodes.flip (x j.rev) := fun a b e =>
      Fin.rev_injective (hx (by have := congrArg FieldNodes.flip e; simpa only [FieldNodes.flip_flip] using this))
    have a1 : (fun j => (u j).1) = fun j => M.read (V j) := funext fun j => (hV j).symm
    have a2 : (fun j : Fin k => M.T.star (u j.rev).1) = fun j => M.read (o.star (V j.rev)) := funext fun j => by rw [← hV, B.star]
    rw [a1, a2, kernel_read B hx, kernel_read B hx' fun j => o.star (V j.rev), points_reflected pt rot rf V hx]
  · rw [prod_noninj hs hx]; simp

end LatticeDag.Split
