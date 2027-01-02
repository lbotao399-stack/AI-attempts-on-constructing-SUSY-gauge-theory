import MeshChiral
import ForestMark

/-! # A two-point bound at every retained block field

The equality with the native forest average is at the level of its
contraction. Neither the equality nor the estimate uses absolute
integrability of the entire vector-valued transfer.
-/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
namespace Paper.Occupied
open YM YM.CF YM.Lattice YM.Wilson YM.Tree MeasureTheory Filter
open YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.CF.Dial YM.CF.Phase
open YM.CF.Tulip YM.CF.Rush YM.CF.Peaks YM.CF.Paige YM.CF.Brace YM.CF.Spire
open YM.CF.Scroll YM.CF.Drapes YM.CF.Fir YM.CF.Tenant YM.CF.Skye YM.CF.Scree
open YM.Push.SectorMeasure (Chi)
open scoped Matrix.Norms.L2Operator Matrix InnerProductSpace ComplexOrder
noncomputable section

private theorem pairs_meas {X Y I J : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace I] [MeasurableSpace J] {K : Y × X → ℝ} (hK : Measurable K) :
    Measurable (fun z : (X × I) × (Y × J) => K (z.2.1,z.1.1)) :=
  hK.comp ((measurable_fst.comp measurable_snd).prodMk (measurable_fst.comp measurable_fst))

private theorem slice_meas {X Y J : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace J] {K : Y × X → ℝ} (hK : Measurable K) (s : X) :
    Measurable (fun u : Y × J => K (u.1,s)) :=
  hK.comp (measurable_fst.prodMk measurable_const)

section Kernel
variable {a b : Side}
    (T : RG.StepData (More a) (More b)) (β : ℝ) (hp : T.IsKernel β SU.group)

def pushContraction (f : Orbit b → ℂ) (s : Orbit a) : ℂ :=
  ∫ u, T.density β u.1 s.1 • f u ∂city b

include hp

theorem pushContraction_balance {f : Orbit b → ℂ} (hf : Integrable f (city b)) :
    Integrable (pushContraction T β f) (city a) ∧
      (∫ s, pushContraction T β f s ∂city a) = ∫ u, f u ∂city b := by
  let K := fun z : Orbit a × Orbit b => T.density β z.2.1 z.1.1
  have hm : Measurable K :=
    pairs_meas (I:=Ids a) (J:=Ids b) hp.meas
  obtain ⟨C,hC⟩ := hp.bound
  let W := fun z : Orbit a × Orbit b => K z • f z.2
  have hi : Integrable W ((city a).prod (city b)) :=
    (hf.comp_snd (city a)).bdd_smul C hm.aestronglyMeasurable
      (ae_of_all _ fun z => (Real.norm_of_nonneg (hp.positive z.2.1 z.1.1)).le.trans (hC z.2.1 z.1.1))
  refine ⟨hi.integral_prod_left,?_⟩
  change (∫ s, (∫ u, W (s,u) ∂city b) ∂city a) = _
  rw [← integral_prod W hi,integral_prod_symm W hi]
  apply integral_congr_ae
  refine ae_of_all _ fun u => ?_
  change (∫ s : Orbit a, T.density β u.1 s.1 • f u ∂city a) = _
  rw [integral_smul_const,city,integral_prod]
  · simp only [integral_const,probReal_univ,one_smul,hp.total]
  exact (hp.integrable u.1).comp_fst _

private theorem push_slice {f : Orbit b → ℂ} (hf : Integrable f (city b)) (s : Orbit a) :
    Integrable (fun u : Orbit b => T.density β u.1 s.1 • f u) (city b) := by
  obtain ⟨C,hC⟩ := hp.bound
  have hm : Measurable (fun u : Orbit b => T.density β u.1 s.1) :=
    slice_meas (J:=Ids b) hp.meas s.1
  exact hf.bdd_smul C hm.aestronglyMeasurable
    (ae_of_all _ fun u => (Real.norm_of_nonneg (hp.positive u.1 s.1)).le.trans (hC u.1 s.1))

theorem pushContraction_chiral {z y r : Orbit b → ℂ}
    (hz : Integrable z (city b)) (hy : Integrable y (city b)) (hr : Integrable r (city b))
    (h : ∀ᵐ u ∂city b, ChiralBound (z u) (y u) (r u)) (s : Orbit a) :
    ChiralBound (pushContraction T β z s) (pushContraction T β y s)
      (pushContraction T β r s) :=
  ChiralBound.integral (h.mono fun u hu => hu.smul (hp.positive u.1 s.1))
    (push_slice T β hp hz s) (push_slice T β hp hy s) (push_slice T β hp hr s)
end Kernel

section Forest
variable {a b B L : Side} {j : ℕ}
variable {o : Odd L.val} {Y : Pricing j L o (Vault.Thread j)} {δ e : ℝ}
variable (P : Grasp Y B δ) (G : Ratio (mid a B) (mid b B))
variable (T : RG.StepData (More (mid a B)) (More (mid b B)))
variable (A : Loom (mid a B)) (D : Loom (mid b B)) (q : Chi) (d : ℝ)
variable (Q : Op Slot) (β : ℝ) (M : Tulip.Male)
variable (h : G.count = L) (k : P.roundZ ≤ (mid a B).val)
variable (g : ∀ (F : Forest (ratio G)) (Z : Pane (mid b B)) (s : Orbit (mid a B)),
    JointB G (seine G F q d Z (A s),A s) e)
variable (he : e ≤ δ) (hd : 0 < δ)
include h k g he hd

theorem forest_pushContraction (v : Orbit (mid b B) → Phys (mid b B)) (s : Orbit (mid a B)) :
    (∫ u, beamZ _ (forestTransfer G T A D q d Q β M v j s u) ∂city (mid b B)) =
      pushContraction T β (fun u => beamZ _ (v u)) s := by
  letI : Nonempty (Forest (ratio G)) := Tree.select _ (show Odd G.count.val from h.symm ▸ o)
  apply integral_congr_ae
  refine ae_of_all _ fun u => ?_
  refine transfer_contraction P G T β M Q
    (fun F s u => (seine G F q d (D u) (A s),A s)) v h k ?_ hd s u
  intro F s u
  have p := g F (D u) s
  exact ⟨p.fg.shrink he,p.cg.shrink he,fun x => (p.follow x).trans he⟩

theorem forest_chiral_bound (hp : T.IsKernel β SU.group)
    (Z W R : Orbit (mid b B) → Phys (mid b B))
    (hz : Integrable (fun u => beamZ _ (Z u)) (city _))
    (hw : Integrable (fun u => beamZ _ (W u)) (city _))
    (hr : Integrable (fun u => beamZ _ (R u)) (city _))
    (hf : ∀ᵐ u ∂city _, ChiralBound (beamZ _ (Z u)) (beamZ _ (W u)) (beamZ _ (R u)))
    (s : Orbit (mid a B)) :
    ChiralBound
      (∫ u, beamZ _ (forestTransfer G T A D q d Q β M Z j s u) ∂city (mid b B))
      (∫ u, beamZ _ (forestTransfer G T A D q d Q β M W j s u) ∂city (mid b B))
      (∫ u, beamZ _ (forestTransfer G T A D q d Q β M R j s u) ∂city (mid b B)) := by
  simp only [forest_pushContraction P G T A D q d Q β M h k g he hd]
  exact pushContraction_chiral T β hp hz hw hr hf s
end Forest
end
end Paper.Occupied
