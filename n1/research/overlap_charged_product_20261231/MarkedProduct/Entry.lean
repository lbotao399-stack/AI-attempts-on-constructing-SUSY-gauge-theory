import MarkedProduct.Branches
import ChargedWave.Inputs

/-! An explicit sufficient input for the charged field in the construction. Matching to the physical columns is a hypothesis. -/

noncomputable section

open Filter Topology Set Function
open MeasureTheory
open LatticeDag LatticeDag.Flow
open scoped SchwartzMap
open GoT GoT.Theory LatticeGap LatticeDag.BoundsSplit LatticeDag.NameList
open LatticeDag.FieldNodes LatticeDag.Decay LatticeDag.Charges
open SparseRunning ChargedWave

namespace MarkedProduct

variable {tr : Trajectory} {R : Renormalization tr} {P : Programme} {n : Names}

def Registered (s : Selection R) (n : Names) (f g : Test) (I : ℝ) : Prop :=
  ∃ (r : Rates) (a h mesh : ℝ) (v : ℕ → ℝ) (M T : ℕ → Six →ₗ[ℂ] Six) (F : ℕ → Form),
    0 < a ∧ 0 < h ∧ 0 < mesh ∧
    (∀ j, ∃ b c : ℂ,
      (r.L:ℂ)^3 • M j rightMass = b • rightMass + c • leftMass ∧
      (r.L:ℂ)^3 • M j leftMass = c • rightMass + b • leftMass ∧ b+c = (v j:ℂ)) ∧
    (∀ j, T j (M j vector) = vector) ∧ Layers s r v ∧
    (∀ᶠ m in atTop,
      let u := level a r.L (tier a h r.L m) T vector
      s.S 2 ![total n,total n] ![dilate (radius h m) f,dilate (radius h m) g] = F m u u) ∧
    Channels r a h mesh I F

theorem of_registered {s : Selection R} {f g : Test} {I : ℝ} (t : Registered s n f g I) :
    Family s n f g I := by
  obtain ⟨r,a,h,y,v,M,T,F,b,p,q,z,left,w,fits,limits⟩ := t
  refine ⟨r,a,h,y,vector,v,M,T,F,b,p,q,vector_ne,?_,left,w,?_,sum_error limits⟩
  · intro j
    obtain ⟨x',y',e,d,g'⟩ := z j
    exact on_sum e d g'
  filter_upwards [fits] with m t'
  have h' := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (radius_pos h m).ne')
  simp only [Identity,observe,← mul_assoc,mul_inv_cancel₀ h',one_mul]
  exact t'

def Original (P : Programme) (n : Names) : Prop :=
  ∀ s, EnergyZero (P.limit s).T →
    ∀ f g : Test, TimeOrdered ![f,g] →
    (∀ x ∈ tsupport f, ‖x‖ < 1) → (∀ x ∈ tsupport g, ‖x‖ < 1) →
    ∀ I : ℝ, 0 < I → profileValue f g = I → Registered s n f g I

theorem charged (z : Original P n) : Pair P n := by
  apply on_source
  intro s e
  obtain ⟨f,g,t,p,q,I,r,x⟩ := positive_profile
  exact ⟨f,g,t,p,q,I,r,x,of_registered (z s e f g t p q I r x)⟩

open LatticeDag.Construct LatticeOpen

theorem for_estimates {op : Selection P.R → Moves} {o : Ordered.Fields P}
    (z : ∀ G t, Theories P op n o G t → Original (withLimit P t) n) :
    ∀ G t, Theories P op n o G t → Pair (withLimit P t) n :=
  fun G t x => charged (z G t x)

end MarkedProduct

#print axioms MarkedProduct.of_registered
#print axioms MarkedProduct.charged
#print axioms MarkedProduct.for_estimates
