import WardDag.SheetExists
import WardDag.AngularDerivative
import WardDag.MeanWardLimit
import WardDag.ProductExists
import WardLib.SheetMotion
import WardLib.SheetMean
import WardLib.SheetTrace
noncomputable section
open scoped ComplexConjugate InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory

/-! T10. The words are families on the tensors of `SheetSpace`; the relations hold in the limit and become exact for
the tests of `SheetTests`. -/
namespace GoT.WardProof
open GoT Ward Theory GoT.WardLib GoT.WardLib.Tens GoT.WardLib.SheetSpace GoT.WardLib.SheetRay GoT.WardLib.SheetMotion
  GoT.WardLib.LabRot

theorem SheetExists : Stmt.RotationCovariance → Ward.AngularFinite → Ward.AngularDerivative → Ward.StarDescent →
    Ward.MeanWardLimit → Ward.AngularDescent → Ward.AngularFrame → Ward.ShortOperator → Ward.Dictionary →
    Ward.ProductExists → Ward.PairDictionary → Ward.SheetExists := by
  intro RC AF _ SD MW AD FR SO Di _ PD T h M Fr hW Hk w
  have hn := w.hn
  have hm := w.hm
  have f1 : T.φb ∈ T.dim w.n := h.dim_mono (by omega) h.φ_dim.2
  have f2 : T.φb ∈ T.dim w.m := h.dim_mono (by omega) h.φ_dim.2
  have fs (g) : T.rot g T.φb = T.φb := (h.φ_scalar g).2
  obtain ⟨b, hb⟩ := (SD T h).2
  obtain ⟨N, a, hN⟩ := SheetFrame.frame FR h w.S (by omega) (by omega) b hb
  obtain ⟨D, ⟨τ⟩, Φ, F1, F2, F3⟩ := ((table AF h (by omega) (by omega) w.S f1 f2).and hN).exists
  obtain ⟨Kc, hK⟩ := col τ h
  refine ⟨d₁ D, d₂ D, Δ D, Kc, fun x₀ h0 u hu o => ?_⟩
  obtain ⟨mw, hmw⟩ := SheetMean.mean h RC MW Di Fr Hk w u hu
  obtain ⟨u1, u2⟩ := gg_unitary Fr hu
  obtain ⟨R, hR⟩ := Turn.isom (gg Fr hu) u1 u2
  obtain ⟨U, hU⟩ := wordU τ h (ρ Fr hu)
  let c : Fin N → ℝ → ℂ := fun k t => a k (Real.exp (-t))
  let fld : EuclideanSpace ℂ (Fin (d₂ D)) → Fin N → Lab T := fun x k => prim Fr hu R Φ k (jj D x)
  let N' : XuGap.AngularWord (probes (Lab T)) (EuclideanSpace ℂ (Fin (d₂ D))) :=
    ⟨Kc.N.n, Kc.N.c, fun x => Kc.N.field (x, conj u), fun x => Kc.N.test (x, conj u), fun x => Kc.N.rem (x, conj u)⟩
  have hN' (x t) : N'.localSum x t = (I * k' T) • inl T (disp τ (Real.exp (-t)) (jj D x) (conj u)) := hK x (conj u) t
  obtain ⟨test, rem, hM⟩ := SheetTests.motion (M.F.nullD u) (M.F.rightHook.q (XuGap.oppositeColumn u)) (Δ D).d N' U c fld
    fun x f => by
      refine (relation τ Fr hu R hR Φ AD SD h RC Di hn hm hb a F1 (jj_mem x) f).congr fun t => ?_
      rw [Δ_d, hU, hN']
  let G : XuGap.AngularMotion (Δ D) Kc.N (conj u) (M.F.nullD u) (M.F.rightHook.q (XuGap.oppositeColumn u)) :=
    { U := U
      M := ⟨N, c, fld, test, rem⟩
      T := SheetTests.push (M.F.nullD u)
      Q := SheetTests.push (M.F.rightHook.q (XuGap.oppositeColumn u))
      hp := fun i v => SheetTests.push_eval _ i v
      hq := fun i v => SheetTests.push_eval _ i v
      motion := fun x i => Eventually.of_forall fun t => congrFun (hM x i) t }
  have ge (V : T.L) : T.par (T.rot (gg Fr hu)⁻¹ V) = T.rot (gg Fr hu)⁻¹ (T.par V) := GoT.WardLib.par_rot _ _
  have st : XuGap.AngularStabilizer G ((Fr.B.rest hu).pointBoost Fr.P hW) x₀ := by
    refine ⟨fun x k => ?_, fun t => ?_⟩
    · change ((Fr.B.rest hu).pointBoost Fr.P hW).parity (prim Fr hu R Φ k (jj D x)) = prim Fr hu R Φ k (jj D x)
      rw [prim, map_smul, inl_apply, SheetRay.parity, ge, F2 _ _ (act_B R (jj_mem x))]
    · obtain ⟨T', R', e1, e2, e3, e4⟩ := stab (Hu R (t * I)) (Hu_star R t) fun x hx => Hu_B R _ hx
      refine ⟨T', R', R', e1, e2, ?_, fun x k => ?_⟩
      · obtain ⟨p0, p3⟩ := plane Fr hu x₀.val (R x₀.val) (hR _) h0 o
        rw [Δ_ev, e3, Hu_ev R _ p0 p3]
      · change ((Fr.B.rest hu).pointBoost Fr.P hW).act t (prim Fr hu R Φ k (jj D x)) =
          (Real.exp (t * 2) : ℂ) • prim Fr hu R Φ k (jj D (T' x))
        rw [prim, prim, map_smul, inl_apply, SheetRay.act, Radial.rot_inv, F3 k t _ (act_B R (jj_mem x)), e4, Hu_turn,
          ← inl_apply, map_smul, map_smul, smul_comm]
  have key : ∀ᶠ t in atTop, w.X.mean.coeff t (M.F.rayCurrent u) + U.localSum ((Δ D).ev x₀) t =
      lab T (w.S.dAt (ρ Fr hu) T.φb (Real.exp (-t)) x₀.val + w.S.dAt T.φb (ρ Fr hu) (Real.exp (-t)) x₀.val) 0 := by
    filter_upwards [small_s (w.S.r₀_pos (1 / 2)), w.coeff, w.X.mean.rotate] with t ht hc hr
    have s0 := Real.exp_pos (-t)
    set s := Real.exp (-t)
    have c0 : w.X.mean.coeff t (lab T (k' T • T.bi T.abar 1 1) 0) =
        lab T (w.D s (k' T • T.bi T.abar 1 1) T.φb + w.D s T.φb (k' T • T.bi T.abar 1 1)) 0 := by
      have hc' (μ) : w.X.mean.coeff t (inl T (T.abar μ)) = inl T (w.D s (T.abar μ) T.φb + w.D s T.φb (T.abar μ)) := hc μ
      rw [← inl_apply, ← inl_apply]
      simp only [Theory.bi, map_smul, map_sum, hc', LinearMap.smul_apply, LinearMap.sum_apply, ← smul_add, map_add,
        ← Finset.sum_add_distrib]
    have m1 : w.X.mean.coeff t (M.F.rayCurrent u) = inl T (word τ s (ρ Fr hu) (SheetSpace.m D)) := by
      rw [word_mean τ h (by omega) (by omega) w.mean s0 ht (ρ_dim Fr hu h), SheetRay.ray Fr hu h RC Di]
      rw [ρ, ← act_gi, ← hr, c0, act_gi, inl_apply, map_add, ← w.mean.cov, ← w.mean.cov, fs]
    rw [m1, Δ_ev, hU, ← map_add, ← map_add, add_sub_cancel, word_e1 τ s0 ht (ρ_dim Fr hu h) x₀.2]
    rfl
  obtain ⟨tr⟩ := SheetTrace.trace h SO PD hn hm w.S x₀ h0 u (ρ Fr hu) (ρ_dim Fr hu h) (ρ_par Fr hu h)
    (SheetRay.ray Fr hu h RC Di) (fun t => w.X.mean.coeff t (M.F.rayCurrent u) + U.localSum ((Δ D).ev x₀) t) key
  exact ⟨{ mean := mw, coeff := hmw, angular := G, stabilizer := st, trace := tr }⟩

end GoT.WardProof
