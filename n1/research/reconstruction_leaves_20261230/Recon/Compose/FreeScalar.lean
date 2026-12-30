import Recon.Compose.Free
import Recon.Compose.FreeStep
import Recon.Stmt.FreeScalar

/-!
# `ScalarStep freeM` from the nodes

`scalarStep_of` uses `FreeFacts freeM`, nodes of `Stmt/Free.lean`, `Stmt/FreeStep.lean` and `Stmt/FreeScalar.lean`.
-/

noncomputable section

open MeasureTheory Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel

namespace Recon.Free

/-! ## Interface -/

section
variable {gr : Grade} {co : Colour} {N : ℕ}

theorem inc_mw (gr : Grade) (co : Colour) {l r : ℤ} {v : E N} (h : MW freeM N l r v) : LW l (inc N v) ∧ RW r (inc N v) := by
  refine ⟨fun w => ?_, fun w => ?_⟩
  · have := h w 1
    rw [Sl2.dg_one] at this
    change rt N _ v = _ at this
    rw [← inc_rot gr co, this, map_smul]; simp
  · have := h 1 w
    rw [Sl2.dg_one] at this
    change rt N _ v = _ at this
    rw [← inc_rot gr co, this, map_smul]; simp

theorem mw_pr (gr : Grade) (co : Colour) (rm : RotMul) {l r : ℤ} {x : Alg} (h : x ∈ Low N) (hl : LW l x) (hr : RW r x) : MW freeM N l r (pr N x) :=
    fun w z => by
  change rt N _ (pr N x) = _
  refine inc_inj ?_
  rw [inc_rot gr co, map_smul, inc_pr h, show ((Sl2.dg w, Sl2.dg z) : SL × SL) = (Sl2.dg w, 1) * (1, Sl2.dg z) by simp, rm, hr, map_smul, hl,
      smul_smul, mul_comm]

/-- Closed vectors with a condition on the left rotations and a dotted weight. -/
theorem closed_left (ho : Homotopy) (gr : Grade) (co : Colour) (we : Weight) (lh : LeftHom) {ι : Type} (A : ι → SL) (k : ι → ℂ) {r : ℤ} {x : Alg}
    (h : x ∈ Low (N + 1)) (hl : ∀ i, rotA (A i, 1) x = k i • x) (hr : RW r x) (c : Qb 0 x = 0) :
    ∃ T ∈ Low N, (∀ i, rotA (A i, 1) T = k i • T) ∧ RW (r + 1) T ∧ x = red x + Qb 0 T := by
  let R (r : ℤ) : Submodule ℂ Alg := (⨅ w : ℂˣ, LinearMap.eqLocus (rotA (1, Sl2.dg w)).toLinearMap (((w ^ r : ℂˣ) : ℂ) • .id)) ⊓
    ⨅ i, LinearMap.eqLocus (rotA (A i, 1)).toLinearMap (k i • .id)
  have mem (r x) : x ∈ R r ↔ RW r x ∧ ∀ i, rotA (A i, 1) x = k i • x := by simp [R, RW, Submodule.mem_iInf, LinearMap.mem_eqLocus]
  have H {r x} (h : x ∈ R r) : hom x ∈ R (r + 1) := (mem _ _).2 ⟨we.hom _ _ ((mem _ _).1 h).1, fun i => by rw
      [← (lh _ _).1, ((mem _ _).1 h).2, map_smul]⟩
  have D {r x} (h : x ∈ R r) : Qb 0 x ∈ R (r - 1) := (mem _ _).2 ⟨we.Qb _ _ ((mem _ _).1 h).1, fun i => by rw
      [← (lh _ _).2, ((mem _ _).1 h).2, map_smul]⟩
  have key : ∀ x ∈ Low (N + 1) ⊓ R r, hom x ∈ Low N ⊓ R (r + 1) ∧ Qb 0 (hom x) + hom (Qb 0 x) ∈ Low (N + 1) ⊓ R r := by
    intro x hx
    have b' := D (H hx.2)
    have d := H (D hx.2)
    rw [add_sub_cancel_right] at b'
    rw [sub_add_cancel] at d
    refine ⟨⟨hom_low gr co hx.1, H hx.2⟩, ⟨add_mem (qb_low gr co (hom_low gr co hx.1)) ?_, add_mem b' d⟩⟩
    have := co.hom _ (co.Qb 0 x (by have := hx.1; rw [low_eq] at this; exact this.2))
    have hx := hx.1
    rw [low_eq] at hx ⊢
    refine ⟨Wd_mono ?_ (gr.hom _ _ (gr.Qb 0 _ x hx.1)), this⟩
    rintro k ⟨a, b, j, d, e⟩
    exact (show k = j by omega) ▸ d
  obtain ⟨T, hT, e⟩ := ho _ _ key x ⟨h, (mem r x).2 ⟨hr, hl⟩⟩ c
  exact ⟨T, hT.1, ((mem _ T).1 hT.2).2, ((mem _ T).1 hT.2).1, e⟩

end

/-! ## `ScalarFacts freeM` -/

/-- The table for `freeM`. -/
def tab : Table freeM where
  S := pr 6 sS
  S2 := pr 12 (sS * sS)
  K := pr 9 sK
  U := pr 10 sU
  G := pr 10 sG
  P := pr 10 sP

theorem scalarFacts_of (ho : Homotopy) (rq : RedQb) (gr : Grade) (co : Colour) (we : Weight) (cm : Comm) (ro : Rot) (rm : RotMul) (lh : LeftHom)
    (cn : Count) (se : Special) (ind : Indep) (rt' : RedTab) (lv : Live) (tw : Twelve) (cu : Curl9) (fk : FlowK) : ScalarFacts freeM tab := by
  have cz {N : ℕ} {v : E N} (h : dq N 0 v = 0) : Qb 0 (inc N v) = 0 := by rw [← inc_dq gr co, h, map_zero]
  have rr (w : ℂˣ) (r : ℤ) {x : Alg} (h : RW r x) : rotA (1, Sl2.dg w) (red x) = ((w ^ r : ℂˣ) : ℂ) • red x := by rw [← we.red_right, h, map_smul]
  have up {v : E 6} : inc 12 (lift6 freeM v) = inc 6 v := by
    have st (N) (v : E N) : inc (N + 1) (freeM.inc N v) = inc N v := inc_pr (low_mono (Nat.le_succ N) (inc_low v))
    change inc 12 (freeM.inc 11 (freeM.inc 10 (freeM.inc 9 (freeM.inc 8 (freeM.inc 7 (freeM.inc 6 v)))))) = _
    rw [st 11, st 10, st 9, st 8, st 7, st 6]
  refine ⟨fun N l r v h hN => ?_, fun v c h => ?_, fun v c h => ?_, ?_, ?_, fun v c h => ?_, fun v c h => ?_, fun v c h f => ?_, ?_, fun e e0 l c =>
      ?_⟩
  · have a := inc_mw gr co h
    exact inc_inj (N := N) (by rw [cn N l r _ (inc_low (N := N) v) a.1 a.2 hN, map_zero])
  · have a := inc_ls (gr := gr) (co := co) h
    obtain ⟨T, hT, -, -, e⟩ := closed_left ho gr co we lh (N := 5) (fun A : SL => A) (fun _ => 1) (inc_low (N := 6) v)
        (fun A => by rw [one_smul]; exact a.1 A) a.2 (cz c)
    rw [rt'.five T hT, map_zero, add_zero] at e
    obtain ⟨x, hx⟩ := rt'.six _ (inc_low (N := 6) v) a.1 a.2 e.symm
    exact ⟨x, inc_inj (N := 6) (by rw [map_smul]; exact hx.trans (congrArg _ (inc_pr se.S).symm))⟩
  · have a := inc_ls (gr := gr) (co := co) h
    obtain ⟨T, hT, -, -, e⟩ := closed_left ho gr co we lh (N := 11) (fun A : SL => A) (fun _ => 1) (inc_low (N := 12) v)
        (fun A => by rw [one_smul]; exact a.1 A) a.2 (cz c)
    obtain ⟨x, y, hx⟩ := tw _ (red_low gr co (inc_low (N := 12) v)) (fun A => by rw [← we.red_left, a.1 A]) (fun w => rr w _ a.2) (rq _).2.2
    refine ⟨x, y, pr 11 T, inc_inj (N := 12) ?_⟩
    let q : E 12 := lift6 freeM (pr 6 sS)
    change _ = inc 12 (x • q + y • pr 12 (sS * sS) + dq 11 0 (pr 11 T))
    have hq : inc 12 q = sS := up.trans (inc_pr se.S)
    rw [map_add, map_add, map_smul, map_smul, hq, inc_pr se.S2, inc_dq gr co, inc_pr hT, ← hx]
    exact e
  · refine ⟨pr 9 sA, pr 9 sB, fun x y h => ind.2 x y ?_, mw_pr gr co rm se.A.1 se.A.2.1 se.A.2.2, mw_pr gr co rm se.B.1 se.B.2.1 se.B.2.2⟩
    have : inc 9 (x • pr 9 sA + y • pr 9 sB) = 0 := (congrArg (inc 9) h).trans (map_zero _)
    rwa [map_add, map_smul, map_smul, inc_pr se.A.1, inc_pr se.B.1] at this
  · refine ⟨pr 8 (sZ 1), fun h => ind.1 1 ?_, mw_pr gr co rm (se.Z 1).1 (se.Z 1).2.2 (se.Z 1).2.1⟩
    rw [← inc_pr (se.Z 1).1]; exact (congrArg (inc 8) h).trans (map_zero _)
  · have a := inc_mw gr co h
    obtain ⟨T, hT, l, r, e⟩ := closed_left ho gr co we lh (N := 7) _ _ (inc_low (N := 8) v) a.1 a.2 (cz c)
    rw [cn 7 3 1 T hT l r (by norm_num), map_zero, add_zero] at e
    exact inc_inj (N := 8) (by rw [rt'.eight _ (inc_low (N := 8) v) a.1 a.2 e.symm, map_zero])
  · have a := inc_mw gr co h
    obtain ⟨T, hT, l, r, e⟩ := closed_left ho gr co we lh (N := 8) _ _ (inc_low (N := 9) v) a.1 a.2 (cz c)
    rw [lv.2 T hT l r, add_zero] at e
    obtain ⟨x, hx⟩ := rt'.nine _ (inc_low (N := 9) v) a.1 a.2 e.symm
    exact ⟨x, inc_inj (N := 9) (by rw [map_smul]; exact hx.trans (congrArg _ (inc_pr se.K.1).symm))⟩
  · have a := inc_mw gr co h
    obtain ⟨T, hT, l, r, e⟩ := closed_left ho gr co we lh (N := 9) _ _ (inc_low (N := 10) v) a.1 a.2 (cz c)
    rw [lv.1 T hT l r, add_zero] at e
    obtain ⟨x, y, z, hx⟩ := rt'.ten _ (inc_low (N := 10) v) a.1 a.2 e.symm fun s => by rw [← inc_rot gr co]; exact congrArg (inc 10) (f s)
    refine ⟨x, y, z, inc_inj (N := 10) ?_⟩
    change _ = inc 10 (x • pr 10 sU + y • pr 10 sG + z • pr 10 sP)
    rw [map_add, map_add, map_smul, map_smul, map_smul, inc_pr se.U.1, inc_pr se.G.1, inc_pr se.P.1]
    exact hx
  · obtain ⟨κ, κ0, fk⟩ := fk
    refine ⟨.X 1, MvPolynomial.isHomogeneous_X ℂ 1, κ, κ0, fun x y z => ?_⟩
    let v : E 10 := x • pr 10 sU + y • pr 10 sG + z • pr 10 sP
    have iv : inc 10 v = x • sU + y • sG + z • sP := by
      simp only [v, map_add, map_smul, inc_pr se.U.1, inc_pr se.G.1, inc_pr se.P.1]
    have ck : dq 9 0 (pr 9 sK) = 0 := inc_inj (by rw [inc_dq gr co, inc_pr se.K.1, ← se.K.2.1, (rq _).2.1, map_zero])
    have cv : dq 10 0 v = 0 := inc_inj (by
      rw [inc_dq gr co, iv, ← se.U.2, ← se.G.2, ← se.P.2]; simp only [map_add, map_smul, (rq _).2.1, smul_zero, add_zero, map_zero])
    set w := bracket (.X 1) 9 10 12 (pr 9 sK) v with hw
    have cw : dq 12 0 w = 0 := by
      rw [hw, ← cm _ 9 10 12 _ v ck (by rw [inc_pr se.K.1]; exact se.K.2.2), cv, map_zero]
    obtain ⟨T, hT, e⟩ := closed_low ho gr co (N := 11) (inc_low w) (cz cw)
    rw [fk _ v x y z (inc_pr se.K.1) iv] at e
    refine ⟨pr 11 T, ?_⟩
    change w = (κ * x) • pr 12 (sS * sS) + dq 11 0 (pr 11 T)
    refine inc_inj ?_
    rw [map_add, map_smul, inc_pr se.S2, inc_dq gr co, inc_pr hT]
    exact e
  · obtain ⟨κ, κ0, ro⟩ := ro
    change E 9 at e
    replace c : dq 9 0 e = 0 := c
    have a := inc_ls (gr := gr) (co := co) l
    obtain ⟨T, hT, hr, eq⟩ := closed_weight ho gr co we (N := 8) (inc_low e) a.2 (cz c)
    rw [cu.2 T hT hr, add_zero] at eq
    obtain ⟨d, hd⟩ := cu.1 _ (inc_low e) a.1 a.2 eq.symm
    have d0 : d ≠ 0 := fun h => e0 (inc_inj (by rw [hd, h, zero_smul, map_zero]))
    have odd : par (inc 9 e) = -inc 9 e := by
      rw [we.par _ (low_pol (inc_low e)).1, a.2, map_smul, a.1]
      have : ((((-1 : ℂˣ) ^ ((3 : ℕ) : ℤ) : ℂˣ)) : ℂ) = -1 := by rw [zpow_natCast]; push_cast; norm_num
      rw [this, neg_one_smul]
    set g : MvPolynomial (Fin 2) ℂ := .X 0 ^ 1 * .X 1 ^ 2
    set v : E 10 := pr 10 sG
    have iv : inc 10 v = sG := inc_pr se.G.1
    set w := bracket g 9 10 8 e v with hw
    have cw : dq 8 0 w = 0 := by
      rw [hw, ← cm _ 9 10 8 _ v c odd, show dq 10 0 v = 0 from inc_inj (by rw [inc_dq gr co, iv, ← se.G.2, (rq _).2.1, map_zero]), map_zero]
    obtain ⟨T, hT, eqw⟩ := closed_low ho gr co (N := 7) (inc_low w) (cz cw)
    have R := ro 1 2 10 8 (d⁻¹ • e) v (by norm_num) (by rw [map_smul, hd, smul_smul, inv_mul_cancel₀ d0, one_smul]) (by rw [iv, se.G.2])
    rw [iv, se.flow, map_smul, LinearMap.smul_apply, ← hw, map_smul, map_smul, inv_smul_eq_iff₀ d0] at R
    rw [R] at eqw
    have k0 : d * (κ * 4) ≠ 0 := mul_ne_zero d0 (mul_ne_zero κ0 (by norm_num))
    refine ⟨g, by simpa [g] using ((MvPolynomial.isHomogeneous_X ℂ 0).pow 1).mul ((MvPolynomial.isHomogeneous_X ℂ 1).pow 2), (d * (κ * 4)) • pr 8
        (sZ 0), pr 7 T, fun h => ?_, fun x y => ?_, ?_⟩
    · have := (smul_eq_zero.1 h).resolve_left k0
      exact ind.1 0 (by rw [← inc_pr (se.Z 0).1]; exact (congrArg (inc 8) this).trans (map_zero _))
    · have := mw_pr gr co rm (se.Z 0).1 (se.Z 0).2.2 (se.Z 0).2.1 x y
      rw [map_smul, this, smul_comm]; rfl
    · change w = (d * (κ * 4)) • pr 8 (sZ 0) + dq 7 0 (pr 7 T)
      refine inc_inj ?_
      rw [map_add, map_smul, inc_pr (se.Z 0).1, inc_dq gr co, inc_pr hT, MulAction.mul_smul, MulAction.mul_smul]
      exact eqw

/-- **`ScalarStep freeM` from the nodes.** The first two lines are nodes of `FreeFacts`. -/
theorem scalarStep_of (ff : FreeFacts freeM) (ho : Homotopy) (rq : RedQb) (gr : Grade) (co : Colour) (we : Weight) (sp : Split) (qq : QbQ)
    (os : OpeStable) (ta : Taylor) (wa : Ward) (sh : Shape) (sl : Slope) (int : Integral) (pa : Parts) (sr : Sphere) (pp : PropPlus) (ct : Contract)
        (fl : Flow) (cu : Curl9)
    (rm : RotMul) (lh : LeftHom) (cn : Count) (se : Special) (ind : Indep) (so : Sorted) (rt' : Sorted → RedTab) (lv : Sorted → Live) (tw : Twelve)
    (ck : ContractK) (fk : ContractK → Sphere → PropPlus → Integral → FlowK)
    (mean : Mean) (ml : Mean → MeanLim) (pr : Mean → Primitive) (vw : VarWt) (lw : Lowest) (wl : WeightLim) : ScalarStep freeM :=
  stepOf vw lw wl (ml mean) (pr mean) ff (scalarFacts_of ho rq gr co we (comm_of sp gr co os ta wa qq sh sl int pa) (rot_of sp gr co os int ct fl)
    rm lh cn se ind (rt' so) (lv so) tw cu (fk ck sr pp int))

end Recon.Free
