import SelectedSector.PointWard

/-! Countably many measurements on one chosen set of class labels.
The only class-density requirement concerns two weak readings of a
fixed smear, with no bound uniform in the cutoff or the label. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

open NativeSchwartz
variable {H W : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup W] [Module ℂ W] {S : JointSpectrum H}
    {F : ContinuumFields S.resolution (Bool × W)}
    {Q bar : Fin 2 → Module.End ℂ W} {s : W} (J : Current Q bar s)

structure Catalogue (W : Type) where
  label : ℕ → W
  q : ℕ → Momentum
  dense : DenseRange q

variable (A : Catalogue W) (T : Tags F Q bar)

def Catalogue.covers : Prop :=
  ∀ f p w (u v x y : S.resolution.smooth),
    ∃ b : ℕ → W, (∀ k, b k ∈ Submodule.span ℂ (range A.label)) ∧
      Tendsto (fun k => ⟪u,T.R f p (b k) v⟫_ℂ) atTop (𝓝 ⟪u,T.R f p w v⟫_ℂ) ∧
      Tendsto (fun k => ⟪x,T.R f p (b k) y⟫_ℂ) atTop (𝓝 ⟪x,T.R f p w y⟫_ℂ)

theorem Catalogue.generated (h : Submodule.span ℂ (range A.label) = ⊤) : A.covers T := by
  intro f p w u v x y
  exact ⟨fun _ => w,fun _ => h.symm ▸ Submodule.mem_top,tendsto_const_nhds,tendsto_const_nhds⟩

def Catalogue.tests (F : ContinuumFields S.resolution (Bool × W)) : Prop :=
  ∀ j p i m k, J.once F j (p,A.label i) (center (A.q m) k).val

theorem Catalogue.extend (h : A.covers T)
    {D E : Module.End ℂ S.resolution.smooth} (e : CoreAdjoint D E)
    (f : OriginalRealCompactTest) (p : Bool)
    (hD : ∀ i, probeWord (T.R f p (A.label i)) D = 0) (w : W) :
    probeWord (T.R f p w) D = 0 := by
  have a (b : W) (hb : b ∈ Submodule.span ℂ (range A.label)) :
      D * T.R f p b = T.R f p b * D := by
    induction hb using Submodule.span_induction with
    | mem t ht => obtain ⟨i,rfl⟩ := ht; exact probe_zero.mp (hD i)
    | zero => rw [map_zero,mul_zero,zero_mul]
    | add a b _ _ ha hb => rw [map_add,mul_add,add_mul,ha,hb]
    | smul z b _ hb => rw [map_smul,mul_smul_comm,smul_mul_assoc,hb]
  apply probe_zero.mpr
  apply core_operator_ext
  intro u v
  obtain ⟨b,hb,h₁,h₂⟩ := h f p w (E u) v u (D v)
  rw [Module.End.mul_apply,Module.End.mul_apply,←adjoint_swap e]
  apply tendsto_nhds_unique (h₁.congr' _) h₂
  filter_upwards with k
  change ⟪(E u:H),(T.R f p (b k) v:H)⟫_ℂ = ⟪(u:H),(T.R f p (b k) (D v):H)⟫_ℂ
  rw [adjoint_swap e,←Module.End.mul_apply,a _ (hb k),Module.End.mul_apply]

def Current.calibrated (F : ContinuumFields S.resolution (Bool × W)) : Prop :=
  ∀ j i (f : SpaceTest), HasCompactSupport (⇑f : Momentum → ℂ) →
    ∀ n : ℕ, tsupport f ⊆ interiorCone n → J.defect F j n i f = 0

theorem Catalogue.calibrate (h : A.covers T) (hw : A.tests J F)
    (hp : ∀ j, CoreAdjoint (F.raisedP j) (F.raisedP j)) : J.calibrated F := by
  rintro j ⟨p,w⟩ f hf n hn
  obtain ⟨E,e⟩ := J.back j n (hp j)
  apply extend_probe F e (p,w) A.dense _ f hf hn
  intro m hm
  have hb := center_support (mem_of_superset ((open_cone n).mem_nhds hm) cone_inside)
  filter_upwards [hb] with k hk
  rw [←T.read (center (A.q m) k) p w]
  apply A.extend T h e
  intro i
  rw [T.read]
  exact J.at_wall T j _ _ (center (A.q m) k).property.1 (hw j p i m k) hk

theorem Current.late (h : J.calibrated F) (i : Bool × W)
    (f : SpaceTest) (hf : HasCompactSupport (⇑f : Momentum → ℂ)) :
    ∀ᶠ n : ℕ in atTop, ∀ j, J.defect F j n i f = 0 := by
  filter_upwards [cover f hf] with n hn
  exact fun j => h j i f hf n hn

#print axioms XuGap.SelectedSector.Catalogue
#print axioms XuGap.SelectedSector.Catalogue.covers
#print axioms XuGap.SelectedSector.Catalogue.generated
#print axioms XuGap.SelectedSector.Catalogue.tests
#print axioms XuGap.SelectedSector.Catalogue.extend
#print axioms XuGap.SelectedSector.Current.calibrated
#print axioms XuGap.SelectedSector.Catalogue.calibrate
#print axioms XuGap.SelectedSector.Current.late
end XuGap.SelectedSector
