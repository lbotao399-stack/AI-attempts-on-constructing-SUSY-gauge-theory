import Recon.Stmt.Free

/-!
# `FreeFacts freeM` from the nodes of `Stmt/Free.lean`

An arrow in a premise of `freeFacts_of` says which nodes a proof may use.
-/

noncomputable section

open MeasureTheory Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel

namespace Recon.Free

/-! ## Interface, from `Split`, `Grade`, `Colour` -/

theorem inc_pr_low (sp : Split) {N : ℕ} {x : Alg} (h : x ∈ Pol) : inc N (pr N x) ∈ Low N ∧ x - inc N (pr N x) ∈ Hi N := by
  obtain ⟨a, ha, hx⟩ := sp N x h
  have : pr N x = pr N a := by rw [← sub_eq_zero, ← map_sub, pr_hi hx]
  rw [this, inc_pr ha]; exact ⟨ha, hx⟩

theorem qb_pol (gr : Grade) (co : Colour) {α : Fin 2} {x : Alg} (h : x ∈ Pol) : Qb α x ∈ Pol :=
    ⟨Wd_mono (Set.subset_univ _) (gr.Qb α _ x h.1), co.Qb α x h.2⟩
theorem q_pol (gr : Grade) (co : Colour) {α : Fin 2} {x : Alg} (h : x ∈ Pol) : Q α x ∈ Pol :=
    ⟨Wd_mono (Set.subset_univ _) (gr.Q α _ x h.1), co.Q α x h.2⟩
theorem red_pol (gr : Grade) (co : Colour) {x : Alg} (h : x ∈ Pol) : red x ∈ Pol := ⟨gr.red _ x h.1, co.red x h.2⟩

theorem rot_low (gr : Grade) (co : Colour) {N : ℕ} (g) {x : Alg} (h : x ∈ Low N) : rotA g x ∈ Low N := by
  rw [low_eq] at h ⊢; exact ⟨gr.rot g _ x h.1, co.rot g x h.2⟩
theorem red_low (gr : Grade) (co : Colour) {N : ℕ} {x : Alg} (h : x ∈ Low N) : red x ∈ Low N := by
  rw [low_eq] at h ⊢; exact ⟨gr.red _ x h.1, co.red x h.2⟩
theorem qb_low (gr : Grade) (co : Colour) {N : ℕ} {α : Fin 2} {x : Alg} (h : x ∈ Low N) : Qb α x ∈ Low (N + 1) := by
  rw [low_eq] at h ⊢
  refine ⟨Wd_mono ?_ (gr.Qb α _ x h.1), co.Qb α x h.2⟩
  rintro k ⟨a, j, ⟨b, c⟩, rfl⟩
  exact ⟨by omega, by omega⟩
theorem hom_low (gr : Grade) (co : Colour) {N : ℕ} {x : Alg} (h : x ∈ Low (N + 1)) : hom x ∈ Low N := by
  rw [low_eq] at h ⊢
  refine ⟨Wd_mono ?_ (gr.hom _ x h.1), co.hom x h.2⟩
  rintro k ⟨a, b, c⟩
  exact ⟨by omega, by omega⟩

theorem qb_hi (gr : Grade) {N : ℕ} {α : Fin 2} {x : Alg} (h : x ∈ Hi N) : Qb α x ∈ Hi (N + 1) := by
  rw [hi_eq] at h ⊢
  refine Wd_mono ?_ (gr.Qb α _ x h)
  rintro k ⟨a, j, b | b, rfl⟩
  · rw [Set.mem_singleton_iff] at b; omega
  · exact Or.inr (Nat.succ_lt_succ b)
theorem red_hi (gr : Grade) {N : ℕ} {x : Alg} (h : x ∈ Hi N) : red x ∈ Hi N := by
  rw [hi_eq] at h ⊢; exact gr.red _ x h

/-- `freeM.rot` and `freeM.δb` with values in `E`. -/
def rt (N : ℕ) (g : GoT.SL2 × GoT.SL2) : E N →ₗ[ℂ] E N := freeM.rot N g
def dq (N : ℕ) (α : Fin 2) : E N →ₗ[ℂ] E (N + 1) := freeM.δb N α

theorem inc_rot (gr : Grade) (co : Colour) {N : ℕ} (g) (v : E N) : inc N (rt N g v) = rotA g (inc N v) := inc_pr (rot_low gr co g (inc_low v))
theorem inc_dq (gr : Grade) (co : Colour) {N : ℕ} (α) (v : E N) : inc (N + 1) (dq N α v) = Qb α (inc N v) := inc_pr (qb_low gr co (inc_low v))

/-- `δb` after the projection. -/
theorem dq_pr (sp : Split) (gr : Grade) {N : ℕ} (α) {x : Alg} (h : x ∈ Pol) : dq N α (pr N x) = pr (N + 1) (Qb α x) := by
  change pr (N + 1) (Qb α (inc N (pr N x))) = _
  rw [← sub_eq_zero, ← map_sub, ← map_sub]
  refine pr_hi ?_
  rw [← neg_sub, map_neg]
  exact neg_mem (qb_hi gr (inc_pr_low sp h).2)

/-- `red` commutes with the projection. -/
theorem red_pr (sp : Split) (gr : Grade) (co : Colour) {N : ℕ} {x : Alg} (h : x ∈ Pol) : red (inc N (pr N x)) = inc N (pr N (red x)) := by
  have a := inc_pr_low sp (N := N) h
  rw [← inc_pr (red_low gr co a.1)]
  congr 1
  rw [← sub_eq_zero, ← map_sub, ← map_sub]
  refine pr_hi ?_
  rw [← neg_sub, map_neg]
  exact neg_mem (red_hi gr a.2)

/-- Closed vectors: the cohomology part and a variation. -/
theorem closed_low (ho : Homotopy) (gr : Grade) (co : Colour) {N : ℕ} {x : Alg} (h : x ∈ Low (N + 1)) (c : Qb 0 x = 0) :
    ∃ T ∈ Low N, x = red x + Qb 0 T :=
  ho (Low (N + 1)) (Low N) (fun x hx => ⟨hom_low gr co hx, add_mem (qb_low gr co (hom_low gr co hx)) (by
    have := co.hom _ (co.Qb 0 x (by rw [low_eq] at hx; exact hx.2))
    rw [low_eq] at hx ⊢
    refine ⟨Wd_mono ?_ (gr.hom _ _ (gr.Qb 0 _ x hx.1)), this⟩
    rintro k ⟨a, b, j, d, e⟩
    obtain rfl : k = j := by omega
    exact d)⟩) x h c

/-- The same with the dotted weight. -/
theorem closed_weight (ho : Homotopy) (gr : Grade) (co : Colour) (we : Weight) {N : ℕ} {r : ℤ} {x : Alg} (h : x ∈ Low (N + 1)) (hr : RW r x)
    (c : Qb 0 x = 0) : ∃ T ∈ Low N, RW (r + 1) T ∧ x = red x + Qb 0 T := by
  let R (r : ℤ) : Submodule ℂ Alg := ⨅ w : ℂˣ, LinearMap.eqLocus (rotA (1, Sl2.dg w)).toLinearMap (((w ^ r : ℂˣ) : ℂ) • .id)
  have mem (r x) : x ∈ R r ↔ RW r x := by simp [R, RW, Submodule.mem_iInf, LinearMap.mem_eqLocus]
  have key : ∀ x ∈ Low (N + 1) ⊓ R r, hom x ∈ Low N ⊓ R (r + 1) ∧ Qb 0 (hom x) + hom (Qb 0 x) ∈ Low (N + 1) ⊓ R r := by
    intro x hx
    have a := (mem _ _).1 hx.2
    have b := we.hom r x a
    have b' := we.Qb _ _ b
    have d := we.hom _ _ (we.Qb _ _ a)
    rw [add_sub_cancel_right] at b'
    rw [sub_add_cancel] at d
    refine ⟨⟨hom_low gr co hx.1, (mem _ _).2 b⟩, ⟨add_mem (qb_low gr co (hom_low gr co hx.1)) ?_, add_mem ((mem _ _).2 b') ((mem _ _).2 d)⟩⟩
    have := co.hom _ (co.Qb 0 x (by have := hx.1; rw [low_eq] at this; exact this.2))
    have hx := hx.1
    rw [low_eq] at hx ⊢
    refine ⟨Wd_mono ?_ (gr.hom _ _ (gr.Qb 0 _ x hx.1)), this⟩
    rintro k ⟨a, b, j, d, e⟩
    exact (show k = j by omega) ▸ d
  obtain ⟨T, hT, e⟩ := ho _ _ key x ⟨h, (mem r x).2 hr⟩ c
  exact ⟨T, hT.1, (mem _ T).1 hT.2, e⟩

/-! ## The bracket -/

/-- The bracket with an odd closed vector commutes with `Q̄⁰_-`. -/
def Comm : Prop := ∀ g a b n (e : E a) (t : E b), dq a 0 e = 0 → par (inc a e) = -inc a e →
  bracket g a (b + 1) (n + 1) e (dq b 0 t) = dq n 0 (bracket g a b n e t)

theorem comm_of (sp : Split) (gr : Grade) (co : Colour) (os : OpeStable) (ta : Taylor) (wa : Ward) (qq : QbQ) (sh : Shape) (sl : Slope)
    (int : Integral) (pa : Parts) : Comm := by
  intro g a b n e t he hp
  refine sub_eq_zero.1 (Sl2.dual_zero fun ℓ => ?_)
  rw [map_sub, sub_eq_zero]
  set A := inc a e with hA
  set V := inc b t with hV
  have AP : A ∈ Pol := low_pol (inc_low e)
  have VP : V ∈ Pol := low_pol (inc_low t)
  have A0 : Qb 0 A = 0 := by rw [hA, ← inc_dq gr co, he, map_zero]
  let ℓ' : Alg →ₗ[ℂ] ℂ := ℓ ∘ₗ pr (n + 1)
  have key (α) (u) : ℓ (dq n 0 (pr n (ope n u (Q α A) V))) = ℓ' (ope n u (Dd α A) V) + ℓ' (ope (n + 1) u (Q α A) (Qb 0 V)) := by
    have QA := q_pol gr co (α := α) AP
    have QV := qb_pol gr co (α := 0) VP
    rw [dq_pr sp gr 0 (os n u _ QA _ VP), wa, (qq α A).1, A0, map_zero, sub_zero, (qq α A).2, hp, map_neg (Q α), neg_neg]
    have := pr_hi (hi_anti (by omega : n + 1 ≤ 2 * n + 4) (ta n (n + 1) (by omega) u _ QA.1 _ QV.1))
    rw [map_sub, sub_eq_zero] at this
    rw [map_add, map_add, ← this]; rfl
  let s₁ (u : E4) : ℂ := (ℓ ∘ₗ dq n 0) (shell g a b n u e t)
  let s₂ (u : E4) : ℂ := ℓ (shell g a (b + 1) (n + 1) u e (dq b 0 t))
  have l (u) : s₁ u - s₂ u = g.eval (z u) * (dcut 0 u * ℓ' (ope n u (Dd 1 A) V) - dcut 1 u * ℓ' (ope n u (Dd 0 A) V)) := by
    have e1 : s₁ u = g.eval (z u) * (dcut 0 u * ℓ (dq n 0 (pr n (ope n u (Q 1 A) V))) -
        dcut 1 u * ℓ (dq n 0 (pr n (ope n u (Q 0 A) V)))) := by
      change ℓ (dq n 0 (g.eval (z u) • pr n (dcut 0 u • ope n u (Q 1 A) V - dcut 1 u • ope n u (Q 0 A) V))) = _
      simp only [map_smul, map_sub, smul_eq_mul]
    have e2 : s₂ u = g.eval (z u) * (dcut 0 u * ℓ' (ope (n + 1) u (Q 1 A) (Qb 0 V)) - dcut 1 u * ℓ' (ope (n + 1) u (Q 0 A) (Qb 0 V))) := by
      rw [hV, ← inc_dq gr co]
      change ℓ (g.eval (z u) • pr (n + 1) (dcut 0 u • ope (n + 1) u (Q 1 A) (inc (b + 1) (dq b 0 t)) -
        dcut 1 u • ope (n + 1) u (Q 0 A) (inc (b + 1) (dq b 0 t)))) = _
      simp only [map_smul, map_sub, smul_eq_mul]; rfl
    rw [e1, e2, key, key]; ring
  have i1 := int g a b n e t (ℓ ∘ₗ dq n 0)
  have i2 := int g a (b + 1) (n + 1) e (dq b 0 t) ℓ
  have hk : ∀ x ∈ Hi (2 * n + 4), ℓ' x = 0 := fun x hx => by
    change ℓ (pr (n + 1) x) = 0
    rw [pr_hi (hi_anti (by omega) hx), map_zero]
  have p : ∫ u, (s₁ u - s₂ u) = 0 := by
    rw [← pa g _ (sh ℓ' n A V)]
    refine integral_congr_ae ?_
    filter_upwards [(compl_mem_ae_iff.mpr (measure_singleton 0) : ∀ᵐ u : E4, u ≠ 0)] with u hu
    rw [l, sl 1 n ℓ' hk A AP.1 V VP.1 u hu, sl 0 n ℓ' hk A AP.1 V VP.1 u hu]
  have p := (integral_sub i1.1 i2.1).symm.trans p
  rw [sub_eq_zero] at p
  exact i2.2.trans (p.symm.trans i1.2.symm)

/-- With `C0`, the bracket acts on the cohomology as `vf`. -/
def Rot : Prop := ∃ κ : ℂ, κ ≠ 0 ∧ ∀ (p q b n : ℕ) (e : E 9) (v : E b), b + 4 = n + 2 * (p + q) → inc 9 e = C0 → red (inc b v) = inc b v →
  red (inc n (bracket (.X 0 ^ p * .X 1 ^ q) 9 b n e v)) = κ • vf p q (inc b v)

theorem rot_of (sp : Split) (gr : Grade) (co : Colour) (os : OpeStable) (int : Integral) (ct : Contract) (fl : Flow) : Rot := by
  obtain ⟨κ, κ0, fl⟩ := fl
  refine ⟨κ, κ0, fun p q b n e v h he hv => sub_eq_zero.1 (Sl2.dual_zero fun ℓ => ?_)⟩
  rw [map_sub, sub_eq_zero]
  set V := inc b v with hV
  have VL := inc_low v
  rw [← hV] at VL
  have VP := low_pol VL
  have CP (α) : Q α C0 ∈ Pol := q_pol gr co ⟨Wd_mono (Set.subset_univ _) gr.C0, co.C0⟩
  have wV := gr.vf p q _ V (by rw [low_eq] at VL; exact VL.1) hv
  have W : vf p q V ∈ Low n := by
    rw [low_eq]
    refine ⟨Wd_mono ?_ wV, co.vf p q V VP.2⟩
    rintro k ⟨a, j, ⟨b, c⟩, d⟩
    exact ⟨by omega, by omega⟩
  have key (α u) : red (inc n (pr n (ope n u (Q α C0) V))) = inc n (pr n (Free.fl α n u V)) := by
    rw [red_pr sp gr co (os n u _ (CP α) _ VP), ct α n u V hv]
  refine ((int _ 9 b n e v (ℓ ∘ₗ red.toLinearMap ∘ₗ inc n)).2).trans ?_
  have f := fl p q b n h.le V (by rw [low_eq] at VL; exact Wd_mono (fun k hk => hk.2) VL.1) hv (ℓ ∘ₗ inc n ∘ₗ pr n)
  simp only [LinearMap.comp_apply] at f
  rw [inc_pr W] at f
  rw [map_smul, smul_eq_mul, ← f]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  change ℓ (red (inc n ((MvPolynomial.X 0 ^ p * MvPolynomial.X 1 ^ q : MvPolynomial (Fin 2) ℂ).eval (z u) •
    pr n (dcut 0 u • ope n u (Q 1 (inc 9 e)) V - dcut 1 u • ope n u (Q 0 (inc 9 e)) V)))) = _
  simp only [he, map_smul, map_sub, key, smul_eq_mul, map_mul, map_pow, MvPolynomial.eval_X]

/-! ## `FreeFacts` -/

theorem inc_ls {gr : Grade} {co : Colour} {N n : ℕ} {v : E N} (h : freeM.LS N n v) : LInv (inc N v) ∧ RW n (inc N v) := by
  refine ⟨fun A => ?_, fun w => ?_⟩
  · rw [← inc_rot gr co]; exact congrArg _ (h.1 A)
  · have := h.2 w
    change rt N (1, Sl2.dg w) v = _ at this
    rw [← inc_rot gr co, this, map_smul]; simp

theorem facts_of (ho : Homotopy) (rq : RedQb) (gr : Grade) (co : Colour) (we : Weight) (eu : Euler) (cm : Comm) (ro : Rot)
    (one : One) (chi' : Chi) (lo : Low8) (cu : Curl9) : FreeFacts freeM where
  one := by
    obtain ⟨x₀, h⟩ := one
    refine ⟨pr 8 x₀, fun e l i => ?_⟩
    have a := inc_ls (gr := gr) (co := co) l
    obtain ⟨c, hc⟩ := h _ (inc_low e) a.1 a.2 fun t => by rw [← inc_rot gr co]; exact congrArg _ (i t)
    exact ⟨c, by have := congrArg (pr 8) hc; rwa [map_smul, pr_inc] at this⟩
  chi := by
    have m : chi ∈ Low 7 := by rw [low_eq]; exact ⟨Wd_mono (by simp) gr.chi, co.chi⟩
    refine ⟨pr 7 chi, fun h => chi'.ne (by rw [← inc_pr m, h, map_zero]), ⟨fun A => inc_inj (?_ : inc 7 (rt 7 _ _) = _),
      fun w => inc_inj (?_ : inc 7 (rt 7 _ _) = _)⟩, fun t => inc_inj (?_ : inc 7 (rt 7 _ _) = _)⟩
    · rw [inc_rot gr co, inc_pr m]; exact chi'.left A
    · rw [inc_rot gr co, map_smul, inc_pr m]; simpa using chi'.right w
    · rw [inc_rot gr co, inc_pr m]; exact chi'.high t
  live (v : E 7) v0 l i (h : dq 7 1 v = 0) := by
    obtain ⟨c, hc⟩ := chi'.only _ (inc_low v) (inc_ls (gr := gr) (co := co) l).2
    have a := inc_dq gr co (N := 7) 1 v
    rw [h, map_zero, hc, map_smul] at a
    rcases smul_eq_zero.1 a.symm with a | a
    · exact v0 (inc_inj (by rw [hc, a, zero_smul, map_zero]))
    · exact chi'.live a
  low (e : E 8) l (h : dq 8 0 e = 0) := by
    have a := (inc_ls (gr := gr) (co := co) l).2
    obtain ⟨T, hT, hr, eq⟩ := closed_weight ho gr co we (N := 7) (inc_low e) a (by rw [← inc_dq gr co, h, map_zero])
    have T0 := lo.2 T hT hr
    rw [T0, map_zero, add_zero] at eq
    exact inc_inj (by rw [lo.1 _ (inc_low e) a eq.symm, map_zero])
  turn (e : E 9) e0 l (h : dq 9 0 e = 0) := by
    obtain ⟨κ, κ0, ro⟩ := ro
    have a := inc_ls (gr := gr) (co := co) l
    obtain ⟨T, hT, hr, eq⟩ := closed_weight ho gr co we (N := 8) (inc_low e) a.2 (by rw [← inc_dq gr co, h, map_zero])
    rw [cu.2 T hT hr, add_zero] at eq
    obtain ⟨c, hc⟩ := cu.1 _ (inc_low e) a.1 a.2 eq.symm
    have c0 : c ≠ 0 := fun h => e0 (inc_inj (by rw [hc, h, zero_smul, map_zero]))
    have odd : par (inc 9 e) = -inc 9 e := by
      rw [we.par _ (low_pol (inc_low e)).1, a.2, map_smul, a.1]
      have : ((((-1 : ℂˣ) ^ ((3 : ℕ) : ℤ) : ℂˣ)) : ℂ) = -1 := by rw [zpow_natCast]; push_cast; norm_num
      rw [this, neg_one_smul]
    refine ⟨.X 0 ^ 1 * .X 1 ^ 1, by simpa using (MvPolynomial.isHomogeneous_X ℂ 0).mul (MvPolynomial.isHomogeneous_X ℂ 1), -(c * κ),
      neg_ne_zero.2 (mul_ne_zero c0 κ0), fun n j (v : E (n + 1)) (hv : dq (n + 1) 0 v = 0) hj => ?_⟩
    replace hj : ∀ y : ℂˣ, rt (n + 1) (Sl2.dg y, 1) v = ((y ^ j : ℂˣ) : ℂ) • v := hj
    change ∃ w : E n, bracket _ 9 (n + 1) (n + 1) e v = _ + dq n 0 w
    have cl : Qb 0 (inc (n + 1) v) = 0 := by rw [← inc_dq gr co, hv, map_zero]
    obtain ⟨T, hT, eqv⟩ := closed_low ho gr co (inc_low v) cl
    have rl := red_low gr co (inc_low v)
    set vr := pr (n + 1) (red (inc (n + 1) v)) with hvr
    have ir : inc (n + 1) vr = red (inc (n + 1) v) := inc_pr rl
    have v_eq : v = vr + dq n 0 (pr n T) := inc_inj (by rw [map_add, ir, inc_dq gr co, inc_pr hT, ← eqv])
    set g : MvPolynomial (Fin 2) ℂ := .X 0 ^ 1 * .X 1 ^ 1
    set w := bracket g 9 (n + 1) (n + 1) e vr with hw
    have cr : dq (n + 1) 0 vr = 0 := inc_inj (by rw [inc_dq gr co, ir, (rq _).2.1, map_zero])
    have cw : dq (n + 1) 0 w = 0 := by rw [hw, ← cm g 9 (n + 1) (n + 1) e vr h odd, cr, map_zero]
    obtain ⟨T', hT', eqw⟩ := closed_low ho gr co (inc_low w) (by rw [← inc_dq gr co, cw, map_zero])
    have e' : inc 9 (c⁻¹ • e) = C0 := by rw [map_smul, hc, smul_smul, inv_mul_cancel₀ c0, one_smul]
    have R := ro 1 1 (n + 1) (n + 1) (c⁻¹ • e) vr (by omega) e' (by rw [ir, (rq _).2.2])
    have lw : LW j (red (inc (n + 1) v)) := fun y => by rw [← we.red_left, ← inc_rot gr co, hj, map_smul, map_smul]
    rw [ir, eu j _ lw, map_smul, LinearMap.smul_apply, ← hw, map_smul, map_smul, inv_smul_eq_iff₀ c0, smul_smul, smul_smul] at R
    rw [R] at eqw
    have w_eq : w = (c * (κ * -j)) • vr + dq n 0 (pr n T') :=
      inc_inj (by rw [map_add, map_smul, ir, inc_dq gr co, inc_pr hT', ← mul_assoc]; exact eqw)
    refine ⟨bracket g 9 n n e (pr n T) + pr n T' + (c * κ * j) • pr n T, ?_⟩
    have : bracket g 9 (n + 1) (n + 1) e v = w + dq n 0 (bracket g 9 n n e (pr n T)) := by
      rw [← cm g 9 n n e _ h odd, hw, ← map_add, ← v_eq]
    rw [this, w_eq, map_add, map_add, map_smul]
    conv_rhs => rw [v_eq]
    module

/-- **`FreeFacts freeM` from the nodes.** -/
theorem freeFacts_of (ho : Homotopy) (rq : RedQb) (gr : Grade) (co : Colour) (we : Weight) (sp : Split) (qq : QbQ) (eu : Euler)
    (os : OpeStable) (ta : Taylor) (wa : Ward) (pd : PropDer) (sh : Shape) (sl : PropDer → Slope)
    (cut : Cut) (int : Shape → Cut → Integral) (pa : Cut → Parts) (sr : Cut → Sphere) (pp : PropPlus) (ct : Contract) (fl : Sphere → PropPlus → Flow)
    (so : Sorted) (one : Sorted → One) (chi' : Sorted → Chi) (lo : Sorted → Low8) (cu : Sorted → Curl9) : FreeFacts freeM :=
  facts_of ho rq gr co we eu (comm_of sp gr co os ta wa qq sh (sl pd) (int sh cut) (pa cut)) (rot_of sp gr co os (int sh cut) ct (fl (sr cut) pp))
    (one so) (chi' so) (lo so) (cu so)

end Recon.Free
