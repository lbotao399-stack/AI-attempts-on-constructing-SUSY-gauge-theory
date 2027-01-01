import CompactPlantDensity
import HilbertCore
import SchwartzDirectionalShift
/-! Fixed actual label list: linear continuous plant of all strict-half
Schwartz profiles, proved from the literal sourceGram and OS radical.
This is the norm-continuity bridge for strong derivatives. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped SchwartzMap Topology InnerProductSpace
open Filter Set
open Step18.Canonical Step19Prep.HeatCore
namespace Step19Prep.WordMomentum

def positiveProfiles (k : ℕ) (axis : Fin 4) (u : ℝ) : Submodule ℂ (JointTest k) where
  carrier := {f | ∀ x∈tsupport f, ∀ j, u<x j axis}
  zero_mem' := by
    intro x hx
    change x ∈ tsupport (fun _ : Configuration k=>(0:ℂ)) at hx
    simp at hx
  add_mem' := by
    intro f g hf hg x hx j
    rcases tsupport_add f g hx with hx|hx
    · exact hf x hx j
    · exact hg x hx j
  smul_mem' := by
    intro c f hf x hx j
    exact hf x (tsupport_smul_subset_right (fun _ : Configuration k=>c) f hx) j

def profileWord {k : ℕ} {axis : Fin 4} {u : ℝ}
    (a : Fin k→Paper.Field) (f : positiveProfiles k axis u) : HalfWord axis u :=
  ⟨⟨k,a,f.val⟩,f.property⟩

variable {S : Hierarchy} {R : LabelReflection} {axis : Fin 4} {u : ℝ}
variable (G : YM.Kernel.Gram (halfGram S actualJointTensor R axis u))
variable {k : ℕ} (a : Fin k→Paper.Field)

theorem profileGram_add (w : HalfWord axis u) (f g : positiveProfiles k axis u) :
    halfGram S actualJointTensor R axis u w (profileWord a (f+g)) =
      halfGram S actualJointTensor R axis u w (profileWord a f)+
      halfGram S actualJointTensor R axis u w (profileWord a g) := by
  have he : actualJointTensor.tensor (reflectedTest axis u w.val.test) ((f:JointTest k)+(g:JointTest k)) =
      actualJointTensor.tensor (reflectedTest axis u w.val.test) (f:JointTest k)+
      actualJointTensor.tensor (reflectedTest axis u w.val.test) (g:JointTest k) := by
    ext x
    simp only [JointTensor.tensor_apply,add_apply,mul_add]
  unfold halfGram sourceGram
  simp only [profileWord,Submodule.coe_add,he,map_add,mul_add,Finset.sum_add_distrib]
  rfl

theorem profileGram_smul (w : HalfWord axis u) (c : ℂ) (f : positiveProfiles k axis u) :
    halfGram S actualJointTensor R axis u w (profileWord a (c • f)) =
      c*halfGram S actualJointTensor R axis u w (profileWord a f) := by
  have he : actualJointTensor.tensor (reflectedTest axis u w.val.test) (c • (f:JointTest k)) =
      c • actualJointTensor.tensor (reflectedTest axis u w.val.test) (f:JointTest k) := by
    ext x
    simp only [JointTensor.tensor_apply,smul_apply,smul_eq_mul]
    ring
  unfold halfGram sourceGram
  simp only [profileWord,Submodule.coe_smul,he,map_smul,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  ring_nf
  rfl

theorem profilePlant_add (f g : positiveProfiles k axis u) :
    G.plant (profileWord a (f+g))=G.plant (profileWord a f)+G.plant (profileWord a g) := by
  apply Step19Prep.Completion.plant_add_of_rows G
  intro w
  have he := congrArg (star : ℂ→ℂ) (profileGram_add (S:=S) (R:=R) a w f g)
  simpa only [←G.measure,Complex.star_def,map_add,inner_conj_symm] using he

theorem profilePlant_smul (c : ℂ) (f : positiveProfiles k axis u) :
    G.plant (profileWord a (c • f))=c • G.plant (profileWord a f) := by
  apply Step19Prep.Completion.plant_smul_of_rows G
  intro w
  have he := congrArg (star : ℂ→ℂ) (profileGram_smul (S:=S) (R:=R) a w c f)
  simpa only [←G.measure,Complex.star_def,map_mul,inner_conj_symm] using he

def profilePlantLinear : positiveProfiles k axis u →ₗ[ℂ] G.H where
  toFun f := G.plant (profileWord a f)
  map_add' := profilePlant_add G a
  map_smul' := profilePlant_smul G a

theorem profilePlant_tendsto {ι : Type*} {l : Filter ι}
    {f : positiveProfiles k axis u} {fn : ι→positiveProfiles k axis u}
    (hf : Tendsto (fun i=>(fn i:JointTest k)) l (𝓝 (f:JointTest k))) :
    Tendsto (fun i=>G.plant (profileWord a (fn i))) l (𝓝 (G.plant (profileWord a f))) := by
  let p := fun i=>G.plant (profileWord a (fn i))
  let b := G.plant (profileWord a f)
  have h11 : Tendsto (fun i=>inner ℂ (p i) (p i)) l (𝓝 (inner ℂ b b)) := by
    simp only [p,b,G.measure]
    exact sourceGram_tendsto S R axis u a a hf hf
  have h10 : Tendsto (fun i=>inner ℂ (p i) b) l (𝓝 (inner ℂ b b)) := by
    simp only [p,b,G.measure]
    exact sourceGram_tendsto S R axis u a a hf tendsto_const_nhds
  have h01 : Tendsto (fun i=>inner ℂ b (p i)) l (𝓝 (inner ℂ b b)) := by
    simp only [p,b,G.measure]
    exact sourceGram_tendsto S R axis u a a tendsto_const_nhds hf
  have hd : Tendsto (fun i=>inner ℂ (p i-b) (p i-b)) l (𝓝 0) := by
    simp only [inner_sub_left,inner_sub_right]
    simpa using (h11.sub h01).sub (h10.sub (tendsto_const_nhds (x:=inner ℂ b b)))
  have hn := (Real.continuous_sqrt.comp Complex.continuous_re).continuousAt.tendsto.comp hd
  simp only [Function.comp_def,Complex.zero_re,Real.sqrt_zero] at hn
  apply tendsto_iff_dist_tendsto_zero.mpr
  change Tendsto (fun i=>dist (p i) b) l (𝓝 0)
  simp only [dist_eq_norm]
  exact hn.congr (fun i=>(norm_eq_sqrt_re_inner (𝕜:=ℂ) (p i-b)).symm)

/-- The norm limit is derived from actual joint Schwartz convergence
including the entire Gram quadratic form, not assumed as continuity. -/
def profilePlantCLM : positiveProfiles k axis u →L[ℂ] G.H where
  toLinearMap := profilePlantLinear G a
  cont := continuous_iff_continuousAt.mpr fun f=>profilePlant_tendsto G a
    ((continuous_subtype_val : Continuous (fun g:positiveProfiles k axis u=>(g:JointTest k))).tendsto f)

end Step19Prep.WordMomentum
