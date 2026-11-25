-- SPDX-License-Identifier: Apache-2.0
import OctoberShellSlope
import OctoberFiniteFourier
import YM.Next.STATIONARY.FullPlanned

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open YM YM.Lattice YM.RG YM.Exterior YM.Precision YM.Wilson YM.Bloch YM.Laurent
open YM.Stationary YM.Stationary.Audience MeasureTheory Filter
open scoped Topology

/-- On the very determinant whose integrated kernel records the finite-torus
    Wilson action, retain its logarithmic slope on every interior shell. -/
theorem stationary_measured (G : Gauge) (h : G.Simple) (σ ε C Z τ A : ℝ)
    (hs : 0 < σ) (he : 0 < ε) (hC : 0 ≤ C) (hZ : 0 ≤ Z) (hτ : 0 < τ) (hA : 0 ≤ A) :
    ∃ D B₀ : ℝ, 0 ≤ D ∧ 0 ≤ B₀ ∧ ∀ (L : Side) (m : ℕ → Side),
      Tendsto (fun i => (m i).val) atTop atTop →
      ∀ (B : Bed) (p : Clip) (R : PathData G) (Λ : ℝ), R.Bounds p τ A Λ →
        Attached B R → B.metric.strip σ C → p.direct ≤ Z →
        (∀ n, Floor B p n ε C) → (∀ i, Bid.Sworn B (m i) G) →
        ∃ (F : Award G) (v E : ℝ) (e : ℕ → ℝ), Tendsto e atTop (𝓝 0) ∧
          (∀ i j, Firm v E (profitable F i j)) ∧
          (∀ i : G.ColorIndex, Tendsto (fun k =>
            let P := PoleTest p R (inch L) (n:=m k)
            ((transverseMode P i 2-2*transverseMode P i 1+transverseMode P i 0) /
              ((2*Real.pi/(m k).val:ℝ):ℂ)^2).re) atTop (𝓝 (alphaPay i (profitable F)))) ∧
          (∀ i, Recorded (profitable F) (PoleTest p R (inch L) (n:=m i)) (cents (m i)*e i)) ∧
          (∀ i, |alphaPay i (profitable F) + G.slopeConstant * Real.log L.val| ≤ D) ∧
          ∀ (i : G.ColorIndex) (r s : ℝ), inch L ≤ r → r < s → s ≤ 1 →
            |cartWeight * (∫ x in orbShell r \ orbShell s, (keelRay F i (exileE x)).re) /
              Real.log (s/r) + G.slopeConstant| ≤ B₀/(8*Real.pi^2)*(s+(inch L/r)^2) := by
  obtain ⟨k,E,hk,_,H,hH,hL⟩ := vintageWilson G
  obtain ⟨v,M,hv,_,Y⟩ := saunter G h σ ε C Z τ A hs hC hZ hτ hA
  let w := min k v
  have hW : 0 < w := lt_min hk hv
  have hx : H.fees w E := hH.less hW (min_le_left ..) le_rfl
  obtain ⟨a,b,ha,hb,V⟩ := astronomy hx hL he hW h C M
  obtain ⟨B₀,hB₀,shell⟩ := wilson_shell_slope h hx hL he hW C M
  let D := cartWeight * costZone a b
  have hD : 0 ≤ D := mul_nonneg cart_weight_pos.le (by unfold costZone; positivity)
  refine ⟨D,B₀,hD,hB₀,fun L m hm B p R Λ hp ht hh hu hX hj => ?_⟩
  obtain ⟨T,hT,hK,HK⟩ := Y m hm B p R Λ hp ht hh hu hX hj
  let X := (T.combine H).cast
  let y := inch L
  let F := amena y G X
  have hs' := hT.less hW (min_le_right ..) le_rfl
  have ht' := hs'.pay hx
  have hr : 0 < y := inch_pos L
  have hy : y ≤ 1 := inch_le _
  have ticket i : Ticket X (fineFlare p R (m:=m i)) := by
    have hl : AnalyticAt ℝ (intended p R (m:=m i)) 0 := (strain p R hp).analytic
    have hw := (Wilson_stream G 2).1 (m i)
    have matchJet := Jar.sequelQ (hl.sub hw) hw (HK i) (hL _)
    rw [sub_add_cancel] at matchJet
    exact Jar.cast_book ht' _ matchJet hp
  have hg i : Awards F (PoleTest p R y (n:=m i)) := gemF (ticket i) hp (hX (m i)) ht (hj i) hr
  let k := min σ (min w (y*(1/128)))
  have hk' : 0 < k := lt_min hs (lt_min hW (by positivity))
  have hw : k ≤ min w (y*(1/128)) := min_le_right ..
  have hm' : Play X k := ht'.live.mono (hw.trans (min_le_left ..))
  have hstrip : B.metric.strip k C := fun i j => (hh i j).mono (min_le_left ..) le_rfl
  have house : HouseWord G B p C ε k C y X := ⟨hm',hstrip,⟨hr,hy⟩,hw.trans (min_le_right ..),
    hk',massifTabs hm' hm ticket hp (hX 1) (fun i => hX (m i)) ht hj hstrip hr hy
      (hw.trans (min_le_right ..)) hk',hX,he⟩
  obtain ⟨z,K,hz,hK',P⟩ := house.done
  obtain ⟨hY,record⟩ := profit F hz hK' P
  let data (i : G.ColorIndex) : Orion H w C ε M := ⟨k,y,i,B,p,T,house,hs',hK⟩
  let err (k : ℕ) := royalty z K*Real.exp (-(z/4)*(m k).val)
  have finite (k : ℕ) : Recorded (profitable F) (PoleTest p R y (n:=m k))
      (cents (m k)*err k) := record _ _ (hg k)
  have decay := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (z/4)
    (by positivity)).comp (tendsto_natCast_atTop_atTop.comp hm)
  have rate : Tendsto (fun k => ((m k).val:ℝ)^2*err k) atTop (𝓝 0) := by
    have scaled := decay.const_mul (royalty z K)
    simpa only [err,Function.comp_def,Real.rpow_two,mul_zero,mul_left_comm] using scaled
  refine ⟨F,z/2,K,err,mesh_tend _ hm (by positivity : 0 < z/4),hY,
    fun i => recorded_slope hm hY finite rate i,finite,?_,?_⟩
  · intro i
    obtain ⟨lower,upper⟩ := V (data i)
    have bound := absoluteGeode i P ha hb hr hy lower upper
    simpa only [F,D,y,inch,inv_inv] using bound
  · exact fun i r s hμ hrs hs₁ => shell (data i) r s hμ hrs hs₁

theorem stationary_construction (G : Gauge) (h : G.Simple) (σ ε C Z τ A : ℝ)
    (hs : 0 < σ) (he : 0 < ε) (hC : 0 ≤ C) (hZ : 0 ≤ Z) (hτ : 0 < τ) (hA : 0 ≤ A) :
    ∃ D B₀ : ℝ, 0 ≤ D ∧ 0 ≤ B₀ ∧ ∀ (L : Side) (m : ℕ → Side),
      Tendsto (fun i => (m i).val) atTop atTop →
      ∀ (B : Bed) (p : Clip) (R : PathData G) (Λ : ℝ), R.Bounds p τ A Λ →
        Attached B R → B.metric.strip σ C → p.direct ≤ Z →
        (∀ n, Floor B p n ε C) → (∀ i, Bid.Sworn B (m i) G) →
        ∃ (F : Award G) (v E : ℝ) (e : ℕ → ℝ), Tendsto e atTop (𝓝 0) ∧
          (∀ i j, Firm v E (profitable F i j)) ∧
          (∀ i, Recorded (profitable F) (PoleTest p R (inch L) (n:=m i)) (cents (m i)*e i)) ∧
          (∀ i, |alphaPay i (profitable F) + G.slopeConstant * Real.log L.val| ≤ D) ∧
          ∀ (i : G.ColorIndex) (r s : ℝ), inch L ≤ r → r < s → s ≤ 1 →
            |cartWeight * (∫ x in orbShell r \ orbShell s, (keelRay F i (exileE x)).re) /
              Real.log (s/r) + G.slopeConstant| ≤ B₀/(8*Real.pi^2)*(s+(inch L/r)^2) := by
  obtain ⟨D,B₀,hD,hB,choose⟩ := stationary_measured G h σ ε C Z τ A hs he hC hZ hτ hA
  refine ⟨D,B₀,hD,hB,fun L m hm B p R Λ hp ht hh hu hX hj => ?_⟩
  obtain ⟨F,v,E,e,converges,strip,_,record,price,shell⟩ := choose L m hm B p R Λ hp ht hh hu hX hj
  exact ⟨F,v,E,e,converges,strip,record,price,shell⟩

/-- The published one-loop existence statement, projected from the kernel
    that also carries the full interior-shell comparison. -/
theorem pouring (G : Gauge) (h : G.Simple) : Fluent G := by
  intro σ ε C Z τ A hs he hC hZ hτ hA
  obtain ⟨D,_,hD,_,choose⟩ := stationary_construction G h σ ε C Z τ A hs he hC hZ hτ hA
  refine ⟨1,D,hD,fun L _ _ m hm B p R Λ hp ht hh hu hX hj => ?_⟩
  obtain ⟨F,v,E,e,converges,strip,record,price,_⟩ := choose L m hm B p R Λ hp ht hh hu hX hj
  exact ⟨profitable F,v,E,e,converges,strip,record,price⟩

end OctoberRecovery.Stationary

#print axioms OctoberRecovery.Stationary.stationary_measured
#print axioms OctoberRecovery.Stationary.stationary_construction
#print axioms OctoberRecovery.Stationary.pouring
