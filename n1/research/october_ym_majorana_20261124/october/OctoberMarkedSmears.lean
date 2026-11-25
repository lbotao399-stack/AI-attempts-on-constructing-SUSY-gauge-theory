-- SPDX-License-Identifier: Apache-2.0
import YM.FullVolume.Finale.Program

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace OctoberRecovery.Sharp
open YM YM.RG YM.Lattice YM.FullVolume YM.FullVolume.Final YM.FullVolume.Ray
open YM.FullVolume.Amp.Beam YM.PhysicalNext.Repeat YM.PhysicalNext.Repeat.Legato
open Campaign Campaign.Face Extraction Filter Set Metric Function MeasureTheory
open scoped Topology ContDiff

/-- The physical radius is positive. Composition with the inverse physical
    scale gives derivatives in the original additive coupling units. -/
private theorem scale_smear {A : ℕ → ℂ → ℂ} {e : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (ha : ∀ N, AnalyticOnNhd ℂ (A N) optics) (he : AnalyticOnNhd ℂ e optics)
    (hc : ∀ K : Set ℂ, K ⊆ optics → IsCompact K → TendstoUniformlyOn A e atTop K) :
    MapsTo (fun z : ℂ => z / (r : ℂ)) (ball (0 : ℂ) r) optics ∧
    (∀ N, AnalyticOnNhd ℂ (fun z => A N (z / (r : ℂ))) (ball (0 : ℂ) r)) ∧
    AnalyticOnNhd ℂ (fun z => e (z / (r : ℂ))) (ball (0 : ℂ) r) ∧
    ∀ j, TendstoLocallyUniformlyOn (fun N => iteratedDeriv j (fun z => A N (z / (r : ℂ))))
      (iteratedDeriv j (fun z => e (z / (r : ℂ)))) atTop (ball (0 : ℂ) r) := by
  let g := fun z : ℂ => z / (r : ℂ)
  have maps : MapsTo g (ball (0 : ℂ) r) optics := by
    intro z hz
    apply mem_ball_zero_iff.mpr
    rw [show g z = z / (r : ℂ) from rfl,norm_div,Complex.norm_real,Real.norm_of_nonneg hr.le]
    exact (div_lt_one hr).2 (mem_ball_zero_iff.mp hz)
  have hol : AnalyticOnNhd ℂ g (ball (0 : ℂ) r) := fun _ _ => analyticAt_id.div_const
  have finite (N : ℕ) : AnalyticOnNhd ℂ (A N ∘ g) (ball (0 : ℂ) r) := (ha N).comp hol maps
  have loc := (tendstoLocallyUniformlyOn_iff_forall_isCompact (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1))).2 hc
  refine ⟨maps,finite,he.comp hol maps,fun j => ?_⟩
  induction j with
  | zero => simpa only [iteratedDeriv_zero,Function.comp_def,g] using loc.comp g maps hol.continuousOn
  | succ j ih =>
    simp_rw [iteratedDeriv_succ]
    apply ih.deriv _ isOpen_ball
    filter_upwards with N
    intro z hz
    rw [iteratedDeriv_eq_iterate]
    exact ((finite N z hz).iterated_deriv j).differentiableAt.differentiableWithinAt

private theorem smears_congr {G : Gauge} {C D : Family G} {n N p : ℕ}
    {v : Fin n → C.book.Token} {u : Fin n → D.book.Token} (t : Test n)
    (same : C = D) (tokens : HEq v u) :
    Order.smears C N p v t = Order.smears D N p u t := by
  subst D
  cases tokens
  rfl

/-- On a fixed compact position patch the same physical coupling disk works
    for every admissible test supported there and every finite stencil up to
    the stated order. The finite values are the actual real trial readings. -/
theorem travel_stencil_derivatives {G : Gauge} {R : Run G} {T : Campaign R}
    {W : Pillars R T} {p n : ℕ} {F : Fan T W p} (travel : Travel p F)
    (v : Fin n → R.family.book.Token) (K : Set (Points n)) (h : ℕ)
    (compact : IsCompact K) (separated : K ⊆ NoHit R.family.S p n) :
    ∃ w : sun, 0 < w.val ∧ w.val ≤ 1/4 ∧
      let r := F.spin.val*w.val*Muse.Contest.beamWidth R.alloy.B.a
      0 < r ∧ (∀ N s, ((F.film (scaleSun w s)).novel.path.rep N p 0).beta =
        R.family.path.levels.clock.bar + r*s.val) ∧
      ∃ D : ℂ → Points n → ℂ, ∀ l : List (Reach n), l.length ≤ h+1 →
        ∃ Q : Points n → ℂ → ℂ,
          (∀ x ∈ K, AnalyticOnNhd ℂ (Q x) (ball (0 : ℂ) r)) ∧
          (∀ z ∈ ball (0 : ℂ) r, ContinuousOn (fun x => Q x z) K) ∧
          (∀ x ∈ K, ∀ z ∈ ball (0 : ℂ) r, Q x z = derive (D z) (l.map Reach.where_) x) ∧
          ∀ t : Test n, suitable R.family.S p t → tsupport t ⊆ K →
            ∃ (A : ℕ → ℂ → ℂ) (e : ℂ → ℂ),
              (∀ᶠ N in atTop, ∀ s : sun, A N ((r*s.val : ℝ) : ℂ) =
                sumOn (fun i => Face.physF F v l w i s) R.family.S p N t) ∧
              (∀ N, AnalyticOnNhd ℂ (A N) (ball (0 : ℂ) r)) ∧
              AnalyticOnNhd ℂ e (ball (0 : ℂ) r) ∧
              (∀ z ∈ ball (0 : ℂ) r, Integrable (fun x : Points n => t x * Q x z) ∧
                e z = t.applyTo (fun x => Q x z)) ∧
              ∀ d, TendstoLocallyUniformlyOn (fun N => iteratedDeriv d (A N))
                (iteratedDeriv d e) atTop (ball (0 : ℂ) r) := by
  obtain ⟨w,Ω,D,hw,hq,_,inside,_,_,_,targets⟩ := (travel.payments n v K h compact separated).work
  let r := F.spin.val*w.val*Muse.Contest.beamWidth R.alloy.B.a
  have hr : 0 < r := mul_pos (mul_pos F.hp hw) (Muse.Contest.raise T.gains)
  have maps : MapsTo (fun z : ℂ => z / (r : ℂ)) (ball (0 : ℂ) r) optics := by
    intro z hz
    apply mem_ball_zero_iff.mpr
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hr.le]
    exact (div_lt_one hr).2 (mem_ball_zero_iff.mp hz)
  have hol : AnalyticOnNhd ℂ (fun z : ℂ => z / (r : ℂ)) (ball (0 : ℂ) r) :=
    fun _ _ => analyticAt_id.div_const
  refine ⟨w,hw,hq,hr,fun N s => Face.price_arc F w N s,fun z => D (z / (r : ℂ)),fun l hl => ?_⟩
  obtain ⟨Q,spatial,point,_,_,_,_,_,tests⟩ := (targets l hl K inside compact).sky
  refine ⟨fun x z => Q x (z / (r : ℂ)),fun x hx => ((point x hx).1).comp hol maps,
    fun z hz => spatial _ (maps hz),fun x hx z hz => (point x hx).2 (maps hz),fun t ht support => ?_⟩
  obtain ⟨A,e,actual,finite,limit,integrals,derivatives⟩ := tests t ht support
  obtain ⟨_,finite',limit',derivatives'⟩ := scale_smear hr finite limit (fun J hJ hC => by
    simpa only [iteratedDeriv_zero] using derivatives 0 J hC hJ)
  refine ⟨fun N z => A N (z / (r : ℂ)),fun z => e (z / (r : ℂ)),?_,finite',limit',
    fun z hz => integrals _ (maps hz),derivatives'⟩
  filter_upwards [actual] with N hN s
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  change A N (((r*s.val : ℝ) : ℂ) / (r : ℂ)) = _
  rw [Complex.ofReal_mul,mul_comm (r : ℂ),mul_div_cancel_right₀ _ hrC]
  exact hN s

/-- For the empty stencil this is the original Wilson smear of the novel
    physical family at every real offset, and of the very same funded family
    at zero. The center integral is the full-mesh limit of that family. -/
theorem jewel_physical_smears {G : Gauge} {R : Run G} {T : Campaign R}
    {W : Pillars R T} (jewel : Jewel R T W) (p n : ℕ) (v : Fin n → R.family.book.Token)
    (t : Test n) (ht : suitable R.family.S p t) :
    ∃ (F : Fan T W p) (w : sun), Travel p F ∧ 0 < w.val ∧ w.val ≤ 1/4 ∧
      let r := F.spin.val*w.val*Muse.Contest.beamWidth R.alloy.B.a
      0 < r ∧ (∀ N s, ((F.film (scaleSun w s)).novel.path.rep N p 0).beta =
        R.family.path.levels.clock.bar + r*s.val) ∧
      ∃ (A : ℕ → ℂ → ℂ) (e : ℂ → ℂ) (Q : Points n → ℂ → ℂ),
        (∀ᶠ N in atTop, ∀ s : sun, A N ((r*s.val : ℝ) : ℂ) =
          Order.smears ((F.film (scaleSun w s)).novel) N p v t) ∧
        (∀ᶠ N in atTop, A N 0 = Order.smears R.family N p v t) ∧
        (∀ N, AnalyticOnNhd ℂ (A N) (ball (0 : ℂ) r)) ∧
        AnalyticOnNhd ℂ e (ball (0 : ℂ) r) ∧
        (∀ z ∈ ball (0 : ℂ) r, Integrable (fun x : Points n => t x * Q x z) ∧
          e z = t.applyTo (fun x => Q x z)) ∧
        (∀ d, TendstoLocallyUniformlyOn (fun N => iteratedDeriv d (A N))
          (iteratedDeriv d e) atTop (ball (0 : ℂ) r)) ∧
        Tendsto (fun N => Order.smears R.family N p v t) atTop (𝓝 (e 0)) := by
  obtain ⟨F,travel⟩ := jewel.serves p
  obtain ⟨w,hw,hq,hr,prices,_,stencils⟩ := travel_stencil_derivatives travel v (tsupport t) 0
    t.hasCompactSupport (readable R.family.S p t ht)
  let r := F.spin.val*w.val*Muse.Contest.beamWidth R.alloy.B.a
  obtain ⟨Q,_,_,_,tests⟩ := stencils [] (Nat.zero_le _)
  obtain ⟨A,e,actual,finite,limit,integrals,derivatives⟩ := tests t ht Subset.rfl
  have realValues : ∀ᶠ N in atTop, ∀ s : sun, A N ((r*s.val : ℝ) : ℂ) =
      Order.smears ((F.film (scaleSun w s)).novel) N p v t := by
    filter_upwards [actual] with N hN s
    exact (hN s).trans (at_probe (C := (F.film (scaleSun w s)).novel) p N t v)
  have scaled : scaleSun w Fan.nucleus = Fan.nucleus := Subtype.ext (zero_mul _)
  have center : ∀ᶠ N in atTop, A N 0 = Order.smears R.family N p v t := by
    filter_upwards [realValues] with N hN
    have equality := (hN Fan.nucleus).trans (smears_congr t ((congrArg (fun s => (F.film s).novel) scaled).trans travel.milestones) HEq.rfl)
    simpa only [show Fan.nucleus.val = 0 from rfl,mul_zero,Complex.ofReal_zero] using equality
  refine ⟨F,w,travel,hw,hq,hr,prices,A,e,Q,realValues,center,finite,limit,integrals,derivatives,?_⟩
  have h : Tendsto (fun N => A N 0) atTop (𝓝 (e 0)) := by
    simpa only [iteratedDeriv_zero] using (derivatives 0).tendsto_at (mem_ball_self hr)
  exact h.congr' center

end OctoberRecovery.Sharp

#print axioms OctoberRecovery.Sharp.travel_stencil_derivatives
#print axioms OctoberRecovery.Sharp.jewel_physical_smears
