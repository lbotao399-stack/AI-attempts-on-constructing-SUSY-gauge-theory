import ForestMark
import YM.CF.Girt.Quay
import YM.CF.Skye.Bent
import YM.Push.SECTOR_MEASURE.Decompose

/-! # Envelope and exact contraction of a marked forest step

The fine input can be an arbitrary bounded measurable vector. The
measurability of the two looms and radius bounds give a measurable
joint background by Skye.brake. Girt.heat_k controls the actual fire,
including its inverse charge, before the native scale map and kernel
are applied. All bounds here are at fixed finite volume.
-/
set_option synthInstance.maxSize 20000
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000
namespace Paper.Occupied
open YM YM.CF YM.Lattice YM.Wilson YM.Tree MeasureTheory
open YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.CF.Dial YM.CF.Phase
open YM.CF.Tulip YM.CF.Rush YM.CF.Peaks YM.CF.Paige YM.CF.Brace YM.CF.Spire
open YM.CF.Scroll YM.CF.Drapes YM.CF.Fir YM.CF.Tenant YM.CF.Skye YM.CF.Scree
open YM.Push.SectorMeasure
open scoped Matrix.Norms.L2Operator Matrix InnerProductSpace
noncomputable section
attribute [local instance] opCStarAlgebra
variable {a b B L : Side} {j : ℕ}
variable {o : Odd L.val} {Y : Pricing j L o (Vault.Thread j)} {δ e : ℝ}
variable (P : Grasp Y B δ) (G : Ratio (mid a B) (mid b B))
variable (T : RG.StepData (More (mid a B)) (More (mid b B)))
variable (A : Loom (mid a B)) (D : Loom (mid b B)) (q : Chi) (d : ℝ)
variable (Q : Op Slot) (β : ℝ) (M : Tulip.Male)
variable (v : Orbit (mid b B) → Phys (mid b B))

private theorem density_envelope {c f : Side} (S : RG.StepData c f)
    (β : ℝ) (hp : S.IsKernel β SU.group) :
    RG.Envelope (fun z : Config SU.group f × Config SU.group c => S.density β z.1 z.2) := by
  obtain ⟨C,hC⟩ := hp.bound
  exact ⟨hp.meas,C,fun z => (Real.norm_of_nonneg (hp.positive z.1 z.2)).trans_le
    (hC z.1 z.2)⟩

theorem forest_density_envelope (hp : T.IsKernel β SU.group) :
    RG.Envelope (fun z : Orbit (mid a B) × Orbit (mid b B) =>
      T.density β z.2.1 z.1.1) :=
  Env.along (density_envelope T β hp)
    (g:=fun z : Orbit (mid a B) × Orbit (mid b B) => (z.2.1,z.1.1))
    ((measurable_fst.comp measurable_snd).prodMk (measurable_fst.comp measurable_fst))

theorem forest_scale_continuous {n : Side} :
    Continuous (fun x : Phys n => scaleZ Q x) := by
  let Z := NormedSpace.exp (-(Tap.plankP n Q))
  exact (continuous_const (y := (skyGlow (mateK n) Z (mateK n))⁻¹)).smul
    (acts (quant Z)).continuous

variable (h : G.count = L) (k : P.roundZ ≤ (mid a B).val)
variable (g : ∀ (F : Forest (ratio G)) (Z : Pane (mid b B)) (s : Orbit (mid a B)),
    JointB G (seine G F q d Z (A s),A s) e)
variable (he : e ≤ δ) (hd : 0 < δ)
variable (hA : Measurable A) (hD : Measurable D)
variable (hr : 0 < d ∧ 2*d < Next.SectorChange.firstRadius SU.group)
variable (ht : ∃ (t : ℕ) (x w r : ℝ), Tax L (ticketT (Vault.Thread j) true) false true x w t r ∧
    t ≤ (mid a B).val ∧ δ ≤ r)
variable (hv : RG.Envelope v)
variable (hp : T.IsKernel β SU.group)

include hA hD hr in
theorem forest_background_measurable (F : Forest (ratio G)) :
    Measurable (fun z : Orbit (mid a B) × Orbit (mid b B) =>
      (seine G F q d (D z.2) (A z.1),A z.1)) := by
  have h₁ : Measurable (fun z : Orbit (mid a B) × Orbit (mid b B) => A z.1) :=
    hA.comp measurable_fst
  exact (((brake G q d F hr.1 hr.2).measurable.comp
    ((hD.comp measurable_snd).prodMk h₁)).prodMk h₁)

include h k g he hd hA hD hr ht hv in
theorem forest_fire_envelope (F : Forest (ratio G)) :
    RG.Envelope (fun z : Orbit (mid a B) × Orbit (mid b B) =>
      fire (Vault.Thread j) G M (unionP (seine G F q d (D z.2) (A z.1),A z.1))
        (cartsL (switchG G).symm (v z.2))) := by
  obtain ⟨t,x,w,r,htax,hs,hr'⟩ := ht
  refine Girt.heat_k h t htax hs hr' hd k
    (fun z : Orbit (mid a B) × Orbit (mid b B) =>
      (seine G F q d (D z.2) (A z.1),A z.1)) (fun z => v z.2) ?_
    (forest_background_measurable G A D q d hA hD hr F)
    (Env.along hv measurable_snd)
  intro z
  have u := g F (D z.2) z.1
  exact ⟨u.fg.shrink he,u.cg.shrink he,fun x => (u.follow x).trans he⟩

include h k g he hd hA hD hr ht hv hp

theorem forestTransfer_envelope :
    RG.Envelope (fun z : Orbit (mid a B) × Orbit (mid b B) =>
      forestTransfer G T A D q d Q β M v j z.1 z.2) := by
  let U (F : Forest (ratio G)) (z : Orbit (mid a B) × Orbit (mid b B)) :=
    fire (Vault.Thread j) G M (unionP (seine G F q d (D z.2) (A z.1),A z.1))
      (cartsL (switchG G).symm (v z.2))
  have hu (F : Forest (ratio G)) : RG.Envelope (U F) :=
    forest_fire_envelope P G A D q d M v h k g he hd hA hD hr ht hv F
  let C (F : Forest (ratio G)) (z : Orbit (mid a B) × Orbit (mid b B)) :=
    T.density β z.2.1 z.1.1 • scaleZ Q (U F z)
  have hc (F : Forest (ratio G)) : RG.Envelope (C F) :=
    Env.scale (forest_density_envelope T β hp)
      (Girt.pole_w (U F) _ (forest_scale_continuous Q) (hu F))
  exact Env.scale (H:=fun _ => (Fintype.card (Forest (ratio G)):ℝ)⁻¹)
    (RG.Envelope.const _) (Env.total Finset.univ hc)

theorem forestIntegral_envelope :
    RG.Envelope (fun s => ∫ u, forestTransfer G T A D q d Q β M v j s u
      ∂city (mid b B)) := by
  have hu := forestTransfer_envelope P G T A D q d Q β M v h k g he hd hA hD hr ht hv hp
  exact Env.marginal (g:=fun z : Orbit (mid b B) × Orbit (mid a B) =>
      forestTransfer G T A D q d Q β M v j z.2 z.1)
    (Env.along (g:=Prod.swap) hu measurable_swap) (city (mid b B))

theorem forestTransfer_integrable :
    Integrable (fun z : Orbit (mid a B) × Orbit (mid b B) =>
      forestTransfer G T A D q d Q β M v j z.1 z.2)
      ((city (mid a B)).prod (city (mid b B))) :=
  Env.integrableX (forestTransfer_envelope P G T A D q d Q β M v
    h k g he hd hA hD hr ht hv hp) _

theorem forestIntegral_contraction :
    (∫ s, beamZ _ (∫ u, forestTransfer G T A D q d Q β M v j s u ∂city (mid b B))
        ∂city (mid a B)) = ∫ u, beamZ _ (v u) ∂city (mid b B) :=
  forest_vector P G T A D q d Q β M v h k g he hd hp
    (forestTransfer_integrable P G T A D q d Q β M v h k g he hd hA hD hr ht hv hp)

end
end Paper.Occupied
