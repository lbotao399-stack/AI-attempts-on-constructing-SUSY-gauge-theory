-- SPDX-License-Identifier: Apache-2.0
import OctoberWilsonStartup
import YM.Extra.WILSON_STARTUP.Comparable

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open Function YM YM.Lattice YM.Wilson YM.RG YM.Precision YM.Exterior YM.Stationary
open Filter YM.WilsonStartup.Design YM.WilsonStartup.Change YM.Push.Uniform
open scoped Topology ContDiff

private theorem matches_det {X ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype ι] [DecidableEq ι] {F H : X → Matrix ι ι ℝ} {x : X}
    (entries : ∀ i j, Matches 2 (fun z => F z i j) (fun z => H z i j) x) :
    Matches 2 (fun z => (F z).det) (fun z => (H z).det) x := by
  classical
  let J (T : X → Matrix ι ι ℝ) : X → ℝ :=
    ∑ s : Equiv.Perm ι, Equiv.Perm.sign s • ∏ i, (fun z => T z (s i) i)
  have formula (T : X → Matrix ι ι ℝ) : (fun z => (T z).det) = J T := by
    ext z
    simp only [J,Matrix.det_apply,Finset.sum_apply,Pi.smul_apply,Finset.prod_apply]
  rw [formula,formula]
  exact matches_sum _ fun s _ => (matches_prod _ fun i _ => entries (s i) i).refl_comp
    (u:=fun y : ℝ => Equiv.Perm.sign s • y)
    (by simp only [Units.smul_def]; exact contDiffAt_id.const_smul _)

/-- Four matching action derivatives at the identity determine the complete
    second-order Taylor expansion of the regularized finite determinant. -/
theorem determinant_jets_of_peak {G : Gauge} {n : Side} (p : Clip) (R : PathData G)
    (peak : ∀ j ≤ 4, SameJet j (mainTerm p R ∘ (represent (n:=n))) (Wilson.energy ∘ represent))
    (μ : ℝ) (hμ : 0 < μ) :
    Matches 2 (PoleTest (n:=n) p R μ) (PoleTest firstClip (wil G) μ) 0 := by
  let E := Link G n
  let U (z : E × E) := input G n z.2 * input G n z.1
  have smooth : Army U 0 :=
    (Army.powL (v:=Prod.snd) contDiffAt_snd).mul (Army.powL (v:=Prod.fst) contDiffAt_fst)
  have one : U 0 = 1 := by simp [U]
  let F := mainTerm p R ∘ U
  let H := mainTerm firstClip (wil G) ∘ U
  have hfour : Matches 4 F H 0 := by
    let Δ := fun z => arm G n 1 (content (U z))
    have zero : Δ 0 = 0 := by simp [Δ,one]
    have regular : ContDiffAt ℝ ω Δ 0 := (arm G n 1).contDiff.contDiffAt.comp _ (smooth.logL one)
    have peak' : Matches 4 (mainTerm p R ∘ (represent (n:=n))) (Wilson.energy ∘ represent) (Δ 0) := by
      rw [zero]
      exact ⟨(peak 0 (by decide)).1,(peak 0 (by decide)).2.1,fun j hj => (peak j hj).2.2⟩
    have exactChart : represent ∘ Δ =ᶠ[𝓝 0] U :=
      (show Tendsto U (𝓝 0) (𝓝 1) from one ▸ smooth.cont.tendsto).eventually content_encodes
    have eqH : H = Wilson.energy ∘ U := funext fun _ => initial_main (p:=firstClip) rfl _
    rw [eqH]
    exact (peak'.comp_refl regular).unchanged (exactChart.fun_comp _) (exactChart.fun_comp _)
  have contact (i j : Lines G n 1) := hfour.diff_vert.diff_vert.refl_comp
    (u:=fun D : E →L[ℝ] E →L[ℝ] ℝ => D (pocket _ i) (pocket _ j))
    ((contDiffAt_id.clm_apply contDiffAt_const).clm_apply contDiffAt_const)
  have hflare (i j : Lines G n 1) :
      Matches 2 (fun z : E => flare p R (input G n z) i j)
        (fun z : E => flare firstClip (wil G) (input G n z) i j) 0 := by
    have atzero : (fun z : E => (z,(0:E))) 0 = 0 := rfl
    have both := (show Matches 2 _ _ ((fun z : E => (z,(0:E))) 0) from atzero ▸ contact i j).comp_refl (f:=fun z : E => (z,(0:E)))
      (contDiffAt_id.prodMk contDiffAt_const)
    simp only [Function.comp_def,vert,F,H,U] at both
    change Matches 2 _ _ 0
    simpa only [flare,damage,LinearMap.toMatrix₂_apply,Work.F05.bend,ContinuousLinearMap.toLinearMap₁₂_apply,
      show ∀ (q : Clip) (R : PathData G) (V : Config G n), burn q R V =
        fun y => mainTerm q R (input G n y * V) from fun _ _ _ => rfl] using both
  have army : Army (input G n) 0 := Army.powL contDiffAt_id
  obtain ⟨mailSmooth,cannonSmooth,ghostSmooth⟩ := memo_flash hμ army
  have regSmooth : Memo (fun x : E => brigadeM (cannon μ (input G n x))) 0 := by
    unfold brigadeM
    intro i j
    simp_rw [Matrix.sum_apply]
    exact ContDiffAt.sum fun k _ =>
      ((Memo.raw (stagehand k G n) (0:E)).spot.cross cannonSmooth |>.cross (Memo.raw (stagehand k G n) (0:E))) i j
  have entries (i j : Lines G n 1) :
      Matches 2 (fun z : E => rankAux (input G n z) p R μ i j)
        (fun z : E => rankAux (input G n z) firstClip (wil G) μ i j) 0 :=
    ((hflare i j).add (matches_self 2 ((mailSmooth.cross mailSmooth.spot) i j))).add
      (matches_self 2 (regSmooth i j))
  have hdet := matches_det entries
  obtain ⟨A,_,b⟩ := bound_arbitrary firstClip G (by rfl) 1 zero_lt_one
  have pos := rank_positive (μ:=μ) (b A le_rfl 0 le_rfl) (level firstClip (by rfl) n (le_refl 1) (le_refl 1))
    (attached firstClip) (top_sworn firstClip (by rfl)) hμ
  have sameBurn : burn firstClip (wil G) (1:Config G n) = burn firstClip (top G firstClip) 1 := by
    funext y
    rw [burn,burn,initial_main (by rfl),main_top firstClip _ (by rfl)]
    simp [diff,bulk,firstClip]
  have hpos : (rankAux (input G n 0) p R μ).det ≠ 0 := by
    rw [hdet.value,input_zero]
    simpa only [rankAux,flare,sameBurn] using pos.det_pos.ne'
  exact hdet.together (matches_self 2 (Memo.det_val ghostSmooth))
    (H:=fun a b => (1/2)*Real.log a - Real.log b)
    (((contDiffAt_fst.log hpos).const_smul (1/2:ℝ)).sub (contDiffAt_snd.log (grenade_safe _ hμ).det_pos.ne'))

/-- Specialization to October's explicit top-scale path prescription. -/
theorem startup_determinant_jets {G : Gauge} {n : Side} (p : Clip) (hp : p.direct ≤ 1)
    (μ : ℝ) (hμ : 0 < μ) :
    Matches 2 (PoleTest (n:=n) p (top G p) μ) (PoleTest firstClip (wil G) μ) 0 :=
  determinant_jets_of_peak p (top G p) (peak p hp) μ hμ

/-- Equality before any torus-size, regulator or momentum limit. -/
theorem startup_transverse_exact {G : Gauge} {n : Side} (p : Clip) (hp : p.direct ≤ 1)
    (μ : ℝ) (hμ : 0 < μ) (i : G.ColorIndex) (j : ℕ) :
    transverseMode (PoleTest (n:=n) p (top G p) μ) i j =
      transverseMode (PoleTest (n:=n) firstClip (wil G) μ) i j := by
  have h := (startup_determinant_jets (G:=G) (n:=n) p hp μ hμ).jets 2 le_rfl
  simp only [transverseMode,noteAt,beat,h]

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.determinant_jets_of_peak
#print axioms OctoberRecovery.Stationary.startup_determinant_jets
#print axioms OctoberRecovery.Stationary.startup_transverse_exact
