import OriginalActualMixedSelectedScoreLTwo432
import OriginalActualHeldMixedScoreMomentCombined432
import Mathlib.Tactic
/-! One actual selected normalized Gaussian and the literal original
Rows-held all-ordered Bell score on the physical protected chart. -/
noncomputable section
open Matrix Set MeasureTheory
open scoped BigOperators ENNReal
namespace XuGap.OriginalActualMixedSelectedScoreComplete432
open Sprint19 ActualSelectedGramWindowBinding851 ActualPhysicalWindowResidual851
 ActualSelectedCovarianceDerived851 OriginalActualMixedSelectedHeld432
 OriginalActualMixedHeldScalar432 OriginalActualHeldScorePrice432
 OriginalActualMixedSelectedScoreLTwo432 OriginalActualHeldMixedScoreMomentCombined432
 OriginalActualHeldMixedBell432 OriginalActualHeldMixedBellBudget432
variable {M:Type*}{I G R H:Type}[Fintype G][DecidableEq G][Fintype R]
 [Fintype I][DecidableEq I][Fintype H]

theorem list_mem_length_le_flatten {p:List M}{P:List (List M)}(h:p∈P):p.length≤P.flatten.length:=by
  induction P with
  | nil=>simp at h
  | cons q P ih=>
    simp only [List.flatten_cons,List.length_append]
    rcases List.mem_cons.mp h with rfl|h
    · omega
    · have :=ih h;omega

theorem actual_selected_score_LTwo
    (α:ℂ)(w:Windows I G)(F:List M→Rows G R)(O:NativeWindowRoster G)
    (J:Finset I)(g:ℝ)(a:(I→ℝ)→List M→I→ℝ)
    (j:(I→ℝ)→H→List M→ℝ)(l:List M)(A:Set (I→ℝ))
    (y a0 Kcov K D V Jinv Jder:ℝ)
    (hy:0<y)(ha:0<a0)(hKcov:0<Kcov)
    (hpos:(selectedCovMixed w F O []).PosDef)
    (hcap:(Kcov•(1:Matrix I I ℝ)-selectedCovMixed w F O []).PosSemidef)
    (hC:∀u,u.length≤l.length→RC (selectedCovMixed w F O u) D)
    (hQ:∀u,u.length≤l.length→RC (selectedHeldInverseMixed w F O u) K)
    (hV:0≤V)(hJi:0≤Jinv)(hJd:0≤Jder)
    (hZ:∀z∈A,∀u,u.length≤l.length→energy (selectedHeldZMixed w F O J g (a z) z u)≤V*(1+energy z))
    (hji:∀z∈A,∀h u,u.length≤l.length→|mixedScalarInv (j z h) u|≤Jinv)
    (hjd:∀z∈A,∀h u,u.length≤l.length→|j z h u|≤Jder)
    (hA:MeasurableSet A)
    (hF:∀ p,p≠[]→p.length≤l.length→Measurable (physicalF α w F O J g a j p)):
    let B:=price (I:=I) (H:=H) α l.length K D V Jinv Jder
    let S:=((partitions l).length:ℝ)*B^l.length
    let C0:=(y/a0)•selectedCovMixed w F O []
    (∫⁻ z,ENNReal.ofReal (‖protectedMixed A (physicalF α w F O J g a j) l z‖^2)
      ∂originalGaussianMeasure944 C0⁻¹)≤ENNReal.ofReal (S^2*((2*l.length).factorial:ℝ)*
        (4*(1+(y/a0)*Kcov)*((Fintype.card I:ℝ)+1))^(2*l.length)*Real.exp (3/4)):=by
  let B:=price (I:=I) (H:=H) α l.length K D V Jinv Jder
  have hK:0≤K:=(hQ [] (by simp)).nonneg
  have hD:0≤D:=(hC [] (by simp)).nonneg
  have hB:1≤B:=by
    dsimp [B,price]
    have h1:0≤(2:ℝ)^l.length*((Fintype.card I:ℝ)*K*D)/2:=by positivity
    have h2:0≤‖α‖*(2:ℝ)^l.length*((2:ℝ)^l.length*K*V):=by positivity
    have h3:0≤(Fintype.card H:ℝ)*(2:ℝ)^l.length*Jinv*Jder:=by positivity
    linarith
  have hblocks:∀P∈partitions l,∀p∈P,p≠[] ∧ p.length≤l.length:=by
    intro P hP p hp
    obtain ⟨hperm,hn⟩:=partition_preserves l P hP
    exact ⟨hn p hp,(list_mem_length_le_flatten hp).trans_eq hperm.length_eq⟩
  have hh:∀z∈A,∀P∈partitions l,∀p∈P,‖physicalF α w F O J g a j p z‖≤B*(1+energy z):=by
    intro z hz P hP p hp
    obtain ⟨hne,hlen⟩:=hblocks P hP p hp
    exact actual_selected_score_bound α w F O J g a j l p hne hlen K D V Jinv Jder z hC hQ hV hJi hJd
      (hZ z hz) (hji z hz) (hjd z hz)
  have hmeas:∀P∈partitions l,∀p∈P,Measurable (physicalF α w F O J g a j p):=by
    intro P hP p hp
    exact hF p (hblocks P hP p hp).1 (hblocks P hP p hp).2
  exact actual_selected_marginal_mixed_score_LTwo A (physicalF α w F O J g a j) l
      (selectedCovMixed w F O []) (Function.Embedding.refl I) y a0 Kcov B
      hy ha hKcov hB hpos hcap hA hmeas hh

end XuGap.OriginalActualMixedSelectedScoreComplete432
#print axioms XuGap.OriginalActualMixedSelectedScoreComplete432.actual_selected_score_LTwo
