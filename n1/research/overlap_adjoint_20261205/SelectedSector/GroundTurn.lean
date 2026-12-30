import SelectedSector.TurnMatrix
import XuGap.ActualOriginalPoincareFiber

/-! A projected word can have either parity, hence the period 4π.
Only scalar matrix derivatives at rapidity zero enter. The generating
curves need not generate the group before taking the topological closure. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {γ v : ℝ → H}

def Turn (B : ℝ → H ≃ₗᵢ[ℂ] H) (u : H) : Prop :=
  ∃ γ v : ℝ → H, γ 0 = u ∧ Function.Periodic γ (4 * Real.pi) ∧
    (∀ t, HasDerivAt γ (v t) t) ∧
    (∀ x y, HasDerivAt (fun t : ℝ => ⟪γ x,B t (γ y)⟫_ℂ)
      (Complex.I * ⟪γ x,v y⟫_ℂ) 0) ∧
    ∀ s, HasDerivAt (fun t : ℝ => ⟪B s u,B t u⟫_ℂ) (Complex.I * ⟪B s u,v 0⟫_ℂ) 0

theorem Turn.fixed {B : ℝ → H ≃ₗᵢ[ℂ] H} {u : H} (h : Turn B u)
    (h0 : ∀ x, B 0 x = x) (hm : ∀ r s x, B (r+s) x = B r (B s x)) (r : ℝ) :
    B r u = u := by
  obtain ⟨γ,v,hu,hp,hd,ht,hb⟩ := h
  have he : γ = fun _ => u := funext fun t =>
    (turn_constant hd (turn_symmetric B h0 hm ht) (by positivity) hp t 0).trans hu
  have hz := hd 0
  rw [he] at hz
  have hv := hz.unique (hasDerivAt_const (0:ℝ) u)
  apply turn_invariant B h0 hm u _ r
  intro s
  simpa only [hv,inner_zero_right,mul_zero] using hb s

variable {L V : Type} [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    (P : ActualOriginalPoincareFiber (L:=L) S) (w : V → H)

def Turns : Prop :=
  ∃ b : Fin 3 → ℝ → L, (∀ j, b j 0 = 1) ∧
    (∀ j s t, b j (s+t) = b j s * b j t) ∧
    Dense (↑(Submonoid.closure (range (fun r : Fin 3 × ℝ => b r.1 r.2))) : Set L) ∧
    ∀ j x, Turn (P.W ∘ b j) (S.cut 0 (w x))

theorem Turns.fixed {P : ActualOriginalPoincareFiber (L:=L) S} {w : V → H}
    (h : Turns P w) (hw : DenseRange w) (g : L) (u : H) (hu : S.cut 0 u = u) :
    P.W g u = u := by
  obtain ⟨b,h0,hm,hb,hT⟩ := h
  let M : Submonoid L :=
    { carrier := {a | P.W a u = u}
      one_mem' := P.one u
      mul_mem' := fun {a c} ha hc => by
        change P.W (a*c) u = u
        rw [P.prod,show P.W c u = u from hc]
        exact ha }
  have hs : Submonoid.closure (range (fun r : Fin 3 × ℝ => b r.1 r.2)) ≤ M := by
    apply Submonoid.closure_le.mpr
    rintro _ ⟨⟨j,t⟩,rfl⟩
    have hB (v : H) : P.W (b j t) (S.cut 0 v) = S.cut 0 v := by
      refine hw.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) fun x => ?_
      apply (hT j x).fixed _ _ t
      · intro y
        rw [Function.comp_apply,h0,P.one]
      · intro r s y
        simp only [Function.comp_apply,hm,P.prod]
    change P.W (b j t) u = u
    simpa only [hu] using hB u
  exact closure_minimal (t:={a | P.W a u = u}) hs (isClosed_eq (P.strong u) continuous_const)
    (hb g)

#print axioms XuGap.SelectedSector.Turn
#print axioms XuGap.SelectedSector.Turn.fixed
#print axioms XuGap.SelectedSector.Turns
#print axioms XuGap.SelectedSector.Turns.fixed
end XuGap.SelectedSector
