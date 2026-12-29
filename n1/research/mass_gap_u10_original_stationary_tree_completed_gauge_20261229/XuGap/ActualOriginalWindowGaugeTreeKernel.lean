import XuGap.ActualOriginalWindowGaugeCurvatureKernel
import Mathlib.Logic.Relation
namespace XuGap
noncomputable section
open Matrix
variable {Site Root Bond : Type} [Fintype Site] [Fintype Root]
omit [Fintype Site] [Fintype Root] in
/-- On the original rooted tree slice, a full gauge potential with
zero gauge-gradient on every fixed tree bond is determined by its
actual rt values. This is why the fine pure-gauge kernel is the
rt-gradient image rather than an independently arbitrary gauge. -/
theorem actualWindowGaugeTreePotential
    (edge: Site → Site → Prop) (rt: Site → Root) (rootSite: Root → Site)
    (hpath:∀ s,Relation.ReflTransGen edge s (rootSite (rt s)))
    (φ: Site → ℝ) (hzero:∀ s t,edge s t→φ s=φ t):
    φ=(fun s=>φ (rootSite (rt s))):=by
  have hconst(s t : Site)(h:Relation.ReflTransGen edge s t):φ s=φ t:=by
    induction h with
    | refl=>rfl
    | tail _ h ih=>exact ih.trans (hzero _ _ h)
  funext s
  exact hconst _ _ (hpath s)
/-- The literal rooted gradient matrix G reads actual fine gradients
of rt-lifted potentials. A physical full gradient in the actual
tree slice therefore lies in ran G. -/
theorem actualWindowGaugeTreeKernel
    (edge: Site → Site → Prop) (rt: Site → Root) (rootSite: Root → Site)
    (hpath:∀ s,Relation.ReflTransGen edge s (rootSite (rt s)))
    (df:Matrix Bond Site ℝ) (G:Matrix Bond Root ℝ)
    (hG:∀ f: Root → ℝ,G.mulVec f=df.mulVec (f∘rt))
    (u: Bond → ℝ) (φ: Site → ℝ) (hu:u=df.mulVec φ)
    (hzero:∀ s t,edge s t→φ s=φ t):
    ∃ f: Root → ℝ,u=G.mulVec f:=by
  let f:=φ∘rootSite
  refine ⟨f,?_⟩
  have he:φ=f∘rt:=actualWindowGaugeTreePotential edge rt rootSite hpath φ hzero
  rw [hu,hG,←he]
#print axioms actualWindowGaugeTreePotential
#print axioms actualWindowGaugeTreeKernel
end
end XuGap
