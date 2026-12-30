import LatticeDag.Charges
import LatticeDag.XiKernel

/-!
# The total variation of a separated word is zero

A charge that has an adjoint and annihilates the vacuum has zero expectation value in every graded commutator with a word. This gives
the statement for operator words; `total_of_ordered` carries it from time-ordered points to all separated points.
`XiSymmetry.lean` applies it to the lattice limit. The proof was found in the review of the leaf `EuclideanWard`, which had this
statement as a second clause.
-/

noncomputable section

open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap LatticeGap.Xi Function

namespace LatticeDag.Xi

open LatticeDag.FieldNodes

theorem vev_varied_eq {T : Theory} (X Y : Module.End ℂ T.U.smooth) (δ : Module.End ℂ T.L)
    (hstar : ∀ v w : T.U.smooth, ⟪(w : T.H), (Y v : T.H)⟫_ℂ = -⟪(X w : T.H), (v : T.H)⟫_ℂ)
    (hvacX : X T.Ω = 0) (hvacY : Y T.Ω = 0)
    (hvar : ∀ V (h : Test), X * T.field V h - T.field (T.par V) h * X = T.field (δ V) h) :
    ∀ l : Word T.L, varied δ (vev T) [] l = 0 := by
  have step : ∀ (l : Word T.L) (pre : Word T.L),
      ⟪(T.Ω : T.H), (wop T pre (X (wop T l T.Ω)) : T.H)⟫_ℂ = varied δ (vev T) pre l := by
    intro l
    induction l with
    | nil =>
      intro pre
      simp [varied, wop, hvacX]
    | cons p l ih =>
      intro pre
      obtain ⟨V, g⟩ := p
      have hv : X (T.field V g (wop T l T.Ω)) =
          T.field (T.par V) g (X (wop T l T.Ω)) + T.field (δ V) g (wop T l T.Ω) := by
        have := congrArg (fun A : Module.End ℂ T.U.smooth => A (wop T l T.Ω)) (hvar V g)
        simp only [LinearMap.sub_apply, Module.End.mul_apply] at this
        rw [← this]; abel
      have hw : wop T (pre ++ [(T.par V, g)]) (X (wop T l T.Ω)) =
          wop T pre (T.field (T.par V) g (X (wop T l T.Ω))) := by
        simp [wop_append, wop]
      have hd : vev T (pre ++ (δ V, g) :: l) =
          ⟪(T.Ω : T.H), (wop T pre (T.field (δ V) g (wop T l T.Ω)) : T.H)⟫_ℂ := by
        simp [vev, wop, List.map_append]
      simp only [varied, wop_cons, Module.End.mul_apply]
      rw [hv, map_add, Submodule.coe_add, inner_add_right, ← hw, ih, ← hd, add_comm]
  intro l
  rw [← step l []]
  have h0 : wop T [] (X (wop T l T.Ω)) = X (wop T l T.Ω) := rfl
  rw [h0]
  have h1 := hstar T.Ω (wop T l T.Ω)
  rw [hvacY, Submodule.coe_zero, inner_zero_right] at h1
  have h2 : ⟪(X (wop T l T.Ω) : T.H), (T.Ω : T.H)⟫_ℂ = 0 := neg_eq_zero.mp h1.symm
  rw [← inner_conj_symm, h2, map_zero]

theorem vev_varied_Q {T : Theory} (ca : Charges.ChargeActionT T) (α : Fin 2) (l : Word T.L) :
    varied (T.δ α) (vev T) [] l = 0 :=
  vev_varied_eq (T.Q α) (T.Qb α) (T.δ α) (ca.star α) (ca.vacuum α).1 (ca.vacuum α).2
    (fun V h => (ca.variation α V h).1) l

theorem vev_varied_Qb {T : Theory} (ca : Charges.ChargeActionT T) (α : Fin 2) (l : Word T.L) :
    varied (T.δb α) (vev T) [] l = 0 :=
  vev_varied_eq (T.Qb α) (T.Q α) (T.δb α)
    (fun v w => by
      have := congrArg conj (ca.star α w v)
      rw [inner_conj_symm, map_neg, inner_conj_symm] at this
      linear_combination this)
    (ca.vacuum α).2 (ca.vacuum α).1 (fun V h => (ca.variation α V h).2) l

/-- The `a`-th term in the graded Leibniz expansion of `δ` on a tuple `V : Fin k → T.L`. -/
def varTuple (T : Theory) (δ : Module.End ℂ T.L) {k : ℕ} (V : Fin k → T.L) (a : Fin k) :
    Fin k → T.L :=
  fun b => if b < a then T.par (V b) else if b = a then δ (V b) else V b

theorem varied_ofFn {T : Theory} (δ : Module.End ℂ T.L) (fn : Word T.L → ℂ) :
    ∀ {k : ℕ} (w : Fin k → T.L × Test) (pre : Word T.L),
      varied δ fn pre (List.ofFn w) =
        ∑ a : Fin k, fn (pre ++ List.ofFn fun b => (varTuple T δ (fun c => (w c).1) a b, (w b).2))
  | 0, w, pre => by simp [varied]
  | k + 1, w, pre => by
    rw [List.ofFn_succ, varied, varied_ofFn δ fn (fun b : Fin k => w b.succ), Fin.sum_univ_succ]
    congr 1
    · congr 2
      rw [List.ofFn_succ]
      refine congrArg₂ List.cons (by simp [varTuple]) (congrArg List.ofFn (funext fun b => ?_))
      · have h1 : ¬ (b.succ < (0 : Fin (k + 1))) := not_lt.mpr (Fin.zero_le _)
        have h2 : b.succ ≠ (0 : Fin (k + 1)) := Fin.succ_ne_zero b
        simp [varTuple, h1, h2]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [List.append_assoc, List.singleton_append]
      congr 2
      rw [List.ofFn_succ]
      congr 1
      · have h0 : (0 : Fin (k + 1)) < a.succ := Fin.succ_pos a
        simp [varTuple, h0]
      · congr 1; funext b
        simp [varTuple, Fin.succ_lt_succ_iff, Fin.succ_inj]

/-- The multilinear sum of `K k x` over all `k` graded variations of `V`. -/
def kerVaried (T : Theory) (K : Ker T.L) (δ : Module.End ℂ T.L) (k : ℕ) (x : Fin k → E4) :
    MultilinearMap ℂ (fun _ : Fin k => T.L) ℂ :=
  ∑ a : Fin k, (K k x).compLinearMap fun b =>
    if b < a then T.par else if b = a then δ else LinearMap.id

theorem kerVaried_apply (T : Theory) (K : Ker T.L) (δ : Module.End ℂ T.L) {k : ℕ}
    (x : Fin k → E4) (V : Fin k → T.L) :
    kerVaried T K δ k x V = ∑ a : Fin k, K k x (varTuple T δ V a) := by
  simp only [kerVaried, MultilinearMap.sum_apply, MultilinearMap.compLinearMap_apply]
  refine Finset.sum_congr rfl fun a _ => congrArg (K k x) (funext fun b => ?_)
  by_cases h1 : b < a
  · simp [varTuple, h1]
  · by_cases h2 : b = a <;> simp [varTuple, h1, h2]

theorem kerVaried_swap {T : Theory} {K : Ker T.L} (cl : Clauses T K) {δ : Module.End ℂ T.L}
    (hpar : ∀ V, T.par (δ V) = -δ (T.par V)) {k : ℕ} {i j : Fin k} (ij : i.val + 1 = j.val)
    {V : Fin k → T.L} (hom : ∀ c, Homg T (V c)) {x : Fin k → E4} (hx : Injective x) :
    kerVaried T K δ k (x ∘ Equiv.swap i j) (V ∘ Equiv.swap i j) = 0 ↔ kerVaried T K δ k x V = 0 := by
  have ne : i ≠ j := Fin.ne_of_lt (Fin.lt_def.mpr (by omega))
  have lt_ij : i < j := Fin.lt_def.mpr (by omega)
  have swap_term : ∀ (U : Fin k → T.L) (si sj : ℂ),
      (si = 1 ∨ si = -1) → (sj = 1 ∨ sj = -1) →
      T.par (U i) = si • U i → T.par (U j) = sj • U j →
      K k (x ∘ Equiv.swap i j) (U ∘ Equiv.swap i j) =
        (if si = -1 ∧ sj = -1 then -1 else 1 : ℂ) * K k x U := by
    intro U si sj hsi hsj hi hj
    rcases hsi with rfl | rfl
    · simp only [one_smul] at hi
      have : ¬ ((1 : ℂ) = -1 ∧ sj = -1) := fun h => by norm_num at h
      rw [if_neg this, one_mul]
      exact cl.even k i j ij U x hx hi
    · rcases hsj with rfl | rfl
      · simp only [one_smul] at hj
        have : ¬ ((-1 : ℂ) = -1 ∧ (1 : ℂ) = -1) := fun h => by norm_num at h
        rw [if_neg this, one_mul]
        have he := cl.even k i j ij (U ∘ Equiv.swap i j) (x ∘ Equiv.swap i j)
          (hx.comp (Equiv.injective _)) (by simpa using hj)
        have h1 : (x ∘ Equiv.swap i j) ∘ Equiv.swap i j = x := funext fun c => congrArg x (Equiv.swap_apply_self i j c)
        have h2 : (U ∘ Equiv.swap i j) ∘ Equiv.swap i j = U := funext fun c => congrArg U (Equiv.swap_apply_self i j c)
        rw [h1, h2] at he
        exact he.symm
      · simp only [neg_smul, one_smul] at hi hj
        rw [if_pos ⟨rfl, rfl⟩, neg_one_mul]
        exact cl.odd k i j ij U x hx hi hj
  obtain ⟨si, hsi, hVi⟩ : ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ T.par (V i) = s • V i := by
    rcases hom i with h | h
    · exact ⟨1, Or.inl rfl, by simp [h]⟩
    · exact ⟨-1, Or.inr rfl, by simp [h]⟩
  obtain ⟨sj, hsj, hVj⟩ : ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ T.par (V j) = s • V j := by
    rcases hom j with h | h
    · exact ⟨1, Or.inl rfl, by simp [h]⟩
    · exact ⟨-1, Or.inr rfl, by simp [h]⟩
  set sgn : ℂ := if si = -1 ∧ sj = -1 then -1 else 1
  have hsgn_ne : sgn ≠ 0 := by unfold sgn; split_ifs <;> norm_num
  suffices hmain : kerVaried T K δ k (x ∘ Equiv.swap i j) (V ∘ Equiv.swap i j) =
      sgn * kerVaried T K δ k x V by
    rw [hmain, mul_eq_zero, or_iff_right hsgn_ne]
  rw [kerVaried_apply, kerVaried_apply, ← Equiv.sum_comp (Equiv.swap i j), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hai : a = i
  · rw [hai, Equiv.swap_apply_left]
    have hU : varTuple T δ (V ∘ Equiv.swap i j) j =
        (Function.update (varTuple T δ V i) j (sj • V j)) ∘ Equiv.swap i j := by
      funext c
      change _ = Function.update (varTuple T δ V i) j (sj • V j) (Equiv.swap i j c)
      by_cases hci : c = i
      · rw [hci, Equiv.swap_apply_left, update_self]
        simp [varTuple, lt_ij, hVj]
      · by_cases hcj : c = j
        · rw [hcj, Equiv.swap_apply_right, update_of_ne ne]
          simp [varTuple]
        · rw [Equiv.swap_apply_of_ne_of_ne hci hcj, update_of_ne hcj]
          have h1 : (c < j) ↔ (c < i) := by
            rw [Fin.lt_def, Fin.lt_def]
            have hci' : c.val ≠ i.val := fun e => hci (Fin.ext e)
            have hcj' : c.val ≠ j.val := fun e => hcj (Fin.ext e)
            omega
          simp [varTuple, hci, hcj, h1, Equiv.swap_apply_of_ne_of_ne hci hcj]
    rw [hU]
    have hpar_di : T.par (δ (V i)) = (-si) • δ (V i) := by
      rw [hpar, hVi, map_smul, ← neg_smul]
    have hsi' : (-si = 1 ∨ -si = -1) := by rcases hsi with rfl | rfl <;> norm_num
    have hsw := swap_term (Function.update (varTuple T δ V i) j (sj • V j)) (-si) sj hsi' hsj
      (by rw [update_of_ne ne]; simp [varTuple, hpar_di])
      (by rw [update_self, map_smul, hVj])
    rw [hsw, (K k x).map_update_smul]
    have hrestore : Function.update (varTuple T δ V i) j (V j) = varTuple T δ V i := by
      funext c
      by_cases hcj : c = j
      · rw [hcj, update_self]; simp [varTuple, not_lt.mpr lt_ij.le, ne.symm]
      · rw [update_of_ne hcj]
    rw [hrestore, smul_eq_mul, ← mul_assoc]
    congr 1
    rcases hsi with rfl | rfl <;> rcases hsj with rfl | rfl <;> norm_num [sgn]
  · by_cases haj : a = j
    · rw [haj, Equiv.swap_apply_right]
      have hU : varTuple T δ (V ∘ Equiv.swap i j) i =
          (Function.update (varTuple T δ V j) i (V i)) ∘ Equiv.swap i j := by
        funext c
        change _ = Function.update (varTuple T δ V j) i (V i) (Equiv.swap i j c)
        by_cases hci : c = i
        · rw [hci, Equiv.swap_apply_left, update_of_ne ne.symm]
          simp [varTuple]
        · by_cases hcj : c = j
          · rw [hcj, Equiv.swap_apply_right, update_self]
            simp [varTuple, not_lt.mpr lt_ij.le, ne.symm]
          · rw [Equiv.swap_apply_of_ne_of_ne hci hcj, update_of_ne hci]
            have h1 : (c < i) ↔ (c < j) := by
              rw [Fin.lt_def, Fin.lt_def]
              have hci' : c.val ≠ i.val := fun e => hci (Fin.ext e)
              have hcj' : c.val ≠ j.val := fun e => hcj (Fin.ext e)
              omega
            simp [varTuple, hci, hcj, h1, Equiv.swap_apply_of_ne_of_ne hci hcj]
      rw [hU]
      have hpar_dj : T.par (δ (V j)) = (-sj) • δ (V j) := by
        rw [hpar, hVj, map_smul, ← neg_smul]
      have hsj' : (-sj = 1 ∨ -sj = -1) := by rcases hsj with rfl | rfl <;> norm_num
      have hsw := swap_term (Function.update (varTuple T δ V j) i (V i)) si (-sj) hsi hsj'
        (by rw [update_self]; exact hVi)
        (by rw [update_of_ne ne.symm]; simp [varTuple, hpar_dj])
      rw [hsw]
      have hrestore : varTuple T δ V j =
          Function.update (Function.update (varTuple T δ V j) i (V i)) i (si • V i) := by
        funext c
        by_cases hci : c = i
        · rw [hci, update_self]; simp [varTuple, lt_ij, hVi]
        · rw [update_of_ne hci, update_of_ne hci]
      conv_rhs =>
        rw [hrestore, (K k x).map_update_smul, update_idem, smul_eq_mul, ← mul_assoc]
      congr 1
      rcases hsi with rfl | rfl <;> rcases hsj with rfl | rfl <;> norm_num [sgn]
    · rw [Equiv.swap_apply_of_ne_of_ne hai haj]
      have hia_ne : i ≠ a := Ne.symm hai
      have hja_ne : j ≠ a := Ne.symm haj
      have h1 : (i < a) ↔ (j < a) := by
        rw [Fin.lt_def, Fin.lt_def]
        have hai' : a.val ≠ i.val := fun e => hai (Fin.ext e)
        have haj' : a.val ≠ j.val := fun e => haj (Fin.ext e)
        omega
      have hU : varTuple T δ (V ∘ Equiv.swap i j) a = (varTuple T δ V a) ∘ Equiv.swap i j := by
        funext c
        change _ = varTuple T δ V a (Equiv.swap i j c)
        by_cases hci : c = i
        · rw [hci, Equiv.swap_apply_left]
          simp [varTuple, hia_ne, hja_ne, h1]
        · by_cases hcj : c = j
          · rw [hcj, Equiv.swap_apply_right]
            simp [varTuple, hia_ne, hja_ne, h1]
          · rw [Equiv.swap_apply_of_ne_of_ne hci hcj]
            simp [varTuple, Equiv.swap_apply_of_ne_of_ne hci hcj]
      rw [hU]
      have hUi : T.par (varTuple T δ V a i) = si • varTuple T δ V a i := by
        by_cases hia : i < a
        · simp [varTuple, hia, hVi, map_smul]
        · simp [varTuple, hia, hia_ne, hVi]
      have hUj : T.par (varTuple T δ V a j) = sj • varTuple T δ V a j := by
        by_cases hja : j < a
        · simp [varTuple, hja, hVj, map_smul]
        · simp [varTuple, hja, hja_ne, hVj]
      exact swap_term (varTuple T δ V a) si sj hsi hsj hUi hUj

theorem kerVaried_perm {T : Theory} {K : Ker T.L} (cl : Clauses T K) {δ : Module.End ℂ T.L}
    (hpar : ∀ V, T.par (δ V) = -δ (T.par V)) {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    ∀ {V : Fin k → T.L} {x : Fin k → E4}, (∀ c, Homg T (V c)) → Injective x →
      (kerVaried T K δ k (x ∘ σ) (V ∘ σ) = 0 ↔ kerVaried T K δ k x V = 0) := by
  rcases k with _ | n
  · intro V x _ _; simp [kerVaried]
  · have m : σ ∈ Submonoid.closure (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
    induction m using Submonoid.closure_induction with
    | mem σ hσ =>
      obtain ⟨i, rfl⟩ := hσ
      intro V x hom hx
      exact kerVaried_swap cl hpar (by simp) hom hx
    | one => intro V x _ _; rfl
    | mul σ τ _ _ hσ hτ =>
      intro V x hom hx
      exact (hτ (fun c => hom _) (hx.comp σ.injective)).trans (hσ hom hx)

theorem total_of_ordered {T : Theory} {K : Ker T.L} (cl : Clauses T K) {ω : Word T.L → ℂ}
    (r : Rep K ω) {δ : Module.End ℂ T.L} (hpar : ∀ V, T.par (δ V) = -δ (T.par V))
    (hord : ∀ k (V : Fin k → T.L) (x : Fin k → E4), (∀ i j, i < j → x i 0 < x j 0) →
      kerVaried T K δ k x V = 0) :
    ∀ l : Word T.L, SepA (tests l) → varied δ ω [] l = 0 := by
  have all_inj : ∀ k (V : Fin k → T.L) (x : Fin k → E4), Injective x → kerVaried T K δ k x V = 0 := by
    intro k V x hx
    have dist_time : ∀ y : Fin k → E4, Injective (fun a => y a 0) → kerVaried T K δ k y V = 0 := by
      intro y hy
      refine homg_ind (kerVaried T K δ k y) (fun U hom => ?_) V
      let σ := Tuple.sort fun a => y a 0
      have mono : StrictMono ((fun a => y a 0) ∘ σ) :=
        (Tuple.monotone_sort fun a => y a 0).strictMono_of_injective (hy.comp σ.injective)
      refine (kerVaried_perm cl hpar σ hom fun a b e => hy (by simp [e])).mp ?_
      exact hord k (U ∘ σ) (y ∘ σ) fun a b l => mono l
    let y (t : ℝ) : Fin k → E4 := fun a => x a + (t * a.val) • e0
    have y0 : y 0 = x := by funext a; simp [y]
    have yc : Continuous y := by fun_prop
    have cont : ContinuousAt (fun z => kerVaried T K δ k z V) x := by
      have : ContinuousOn (fun z => ∑ a : Fin k, K k z (varTuple T δ V a)) {z | Injective z} :=
        continuousOn_finset_sum _ fun a _ => (cl.smooth k _).continuousOn
      have ca := this.continuousAt ((injective_open k).mem_nhds hx)
      simpa only [kerVaried_apply] using ca
    have lim : Tendsto (fun t => kerVaried T K δ k (y t) V) (𝓝[>] 0) (𝓝 (kerVaried T K δ k x V)) := by
      have c' : ContinuousAt (fun z => kerVaried T K δ k z V) (y 0) := by rwa [y0]
      have hcomp := (c'.comp (f := y) yc.continuousAt).tendsto
      simp only [Function.comp_def, y0] at hcomp
      exact hcomp.mono_left nhdsWithin_le_nhds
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
      · have hc : ContinuousAt (fun t : ℝ => (x a 0 + t * a.val) - (x b 0 + t * b.val)) 0 := by fun_prop
        filter_upwards [nhdsWithin_le_nhds (hc.eventually_ne (by simpa using sub_ne_zero.mpr e))] with t ht _
        rw [time, time]
        exact sub_ne_zero.mp ht
    refine tendsto_nhds_unique lim (tendsto_const_nhds.congr' ?_)
    filter_upwards [ev] with t ht
    exact (dist_time (y t) fun a b e => by_contra fun n => ht a b n e).symm
  intro l hl
  obtain ⟨k, w, rfl⟩ : ∃ (k : ℕ) (w : Fin k → T.L × Test), l = List.ofFn w :=
    ⟨l.length, l.get, (List.ofFn_get l).symm⟩
  have hw : Sp (fun b => (w b).2) := (sepA_tests w).1 hl
  rw [varied_ofFn]
  simp only [List.nil_append]
  have hrep : ∀ a : Fin k,
      ω (List.ofFn fun b => (varTuple T δ (fun c => (w c).1) a b, (w b).2)) =
        ∫ x : Fin k → E4, K k x (varTuple T δ (fun c => (w c).1) a) * ∏ b, (w b).2 (x b) :=
    fun a => r k _ hw
  simp only [hrep]
  rw [← integral_finset_sum _ fun a _ => dens_integrable cl _ hw]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  rw [← Finset.sum_mul, ← kerVaried_apply]
  by_cases hx : Injective x
  · rw [all_inj k _ x hx, zero_mul]; rfl
  · rw [prod_noninj hw hx, mul_zero]; rfl

end LatticeDag.Xi
