import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Group.Conj
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Exact finite-order discrepancy in the pre-rotation actual label
representation. No diagonalization, characteristic polynomial or
continuum field covariance. Local shell/free-limit inputs remain
explicit in the actual representation binding. -/
namespace ActualPreRotation
open Filter
open scoped Topology BigOperators
noncomputable section
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- No nontrivial finite-order element of a fixed order can tend to
one in a normed algebra. Use a finite geometric sum, not eigenvalues. -/
theorem finiteOrder_near_one {m : ℕ} (hm : 0<m) (K : ℕ→A)
    (hpow : ∀ q,K q^m=1)
    (hlim : Tendsto K atTop (𝓝 1)) :
    ∀ᶠ q in atTop, K q=1 := by
  let S : ℕ→A := fun q => ∑ i in Finset.range m, K q^i
  have hcont : Continuous (fun z : A => ∑ i in Finset.range m, z^i) :=
    continuous_finset_sum _ fun i _ => continuous_pow i
  have hS : Tendsto S atTop (𝓝 ((m:ℂ) • (1:A))) := by
    have h := (hcont.continuousAt (x:=1)).tendsto.comp hlim
    simpa [S,Finset.sum_const,Finset.card_range,Nat.cast_smul_eq_nsmul] using h
  have hdist : Tendsto (fun q=> ‖(m:ℂ) • (1:A)-S q‖) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.sub hS).norm
  have hmr : (0:ℝ)<m := by exact_mod_cast hm
  have hnear : ∀ᶠ q in atTop, ‖(m:ℂ) • (1:A)-S q‖ < m :=
    hdist.eventually (gt_mem_nhds hmr)
  filter_upwards [hnear] with q hq
  have hzero : (K q-1)*S q=0 := by
    change (K q-1)*(∑ i in Finset.range m, K q^i)=0
    rw [mul_geom_sum,hpow q,sub_self]
  have he : (m:ℂ) • (K q-1)=(K q-1)*((m:ℂ) • (1:A)-S q) := by
    rw [mul_sub,hzero,sub_zero,mul_smul_comm,mul_one]
  have hn : (m:ℝ)*‖K q-1‖ ≤ ‖K q-1‖*‖(m:ℂ) • (1:A)-S q‖ := by
    calc
      _ = ‖(m:ℂ) • (K q-1)‖ := by rw [norm_smul,Complex.norm_natCast]
      _ = ‖(K q-1)*((m:ℂ) • (1:A)-S q)‖ := congrArg norm he
      _ ≤ _ := norm_mul_le _ _
  by_contra hne
  have hp : 0<‖K q-1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hh := mul_lt_mul_of_pos_left hq hp
  exact (not_lt_of_ge hn) (by simpa [mul_comm] using hh)

/-- A finite-order discrepancy that is conjugated arbitrarily close
to one is itself one. The matrices may be in any fixed normed
coordinate carrier. -/
theorem finiteOrder_conjugated_limit {m : ℕ} (hm : 0<m) (K : Aˣ)
    (hpow : K^m=1) (I : ℕ→Aˣ)
    (hlim : Tendsto (fun q=> (↑((I q)⁻¹*K*I q):A)) atTop (𝓝 1)) : K=1 := by
  let C : ℕ→A := fun q=> (↑((I q)⁻¹*K*I q):A)
  have hp : ∀ q,C q^m=1 := by
    intro q
    have h : ((I q)⁻¹*K*I q)^m=1 := by
      calc
        _ = (I q)⁻¹*K^m*I q := by
          simpa only [inv_inv] using
            (conj_pow (a:=(I q)⁻¹) (b:=K) (i:=m))
        _ = _ := by rw [hpow]; simp
    simpa [C] using congrArg (fun u : Aˣ => (u:A)) h
  obtain ⟨q,hq⟩ := (finiteOrder_near_one hm C hp hlim).exists
  have hc : (I q)⁻¹*K*I q=1 := Units.ext hq
  calc
    K = I q*((I q)⁻¹*K*I q)*(I q)⁻¹ := by group
    _ = 1 := by rw [hc]; simp

/-- Both actions have the same adjoint action on every actual
infinitesimal label generator. Therefore their discrepancy
commutes with the generators in the actual algebra. -/
theorem discrepancy_commutes (D E : Aˣ) (X : A)
    (h : (D:A)*X*(↑D⁻¹:A)=(E:A)*X*(↑E⁻¹:A)) :
    Commute (↑(D⁻¹*E):A) X := by
  change (↑D⁻¹:A)*(E:A)*X=X*((↑D⁻¹:A)*(E:A))
  have h' := congrArg (fun Y=> (↑D⁻¹:A)*Y*(E:A)) h
  have hl : (↑D⁻¹:A)*((D:A)*X*(↑D⁻¹:A))*(E:A) =
      X*((↑D⁻¹:A)*(E:A)) := by
    calc
      _ = (((↑D⁻¹:A)*(D:A))*X)*((↑D⁻¹:A)*(E:A)) := by simp [mul_assoc]
      _ = _ := by simp
  have hr : (↑D⁻¹:A)*((E:A)*X*(↑E⁻¹:A))*(E:A) =
      (↑D⁻¹:A)*(E:A)*X := by
    calc
      _ = ((↑D⁻¹:A)*(E:A)*X)*((↑E⁻¹:A)*(E:A)) := by simp [mul_assoc]
      _ = _ := by simp
  rw [hl,hr] at h'
  exact h'.symm

/-- Integrated action is a finite product of actual planar
exponentials, so centralization of infinitesimal generators implies
centralization of that action without physical rotation invariance. -/
theorem discrepancy_commutes_integrated [NormedAlgebra ℚ A] [CompleteSpace A]
    (D E : Aˣ) (Xs : List A)
    (h : ∀ X∈Xs,(D:A)*X*(↑D⁻¹:A)=(E:A)*X*(↑E⁻¹:A))
    (hword : (E:A)=(Xs.map NormedSpace.exp).prod) :
    Commute (D⁻¹*E) E := by
  have hc : Commute (↑(D⁻¹*E):A) (E:A) := by
    rw [hword]
    apply Commute.list_prod_right
    intro X hX
    obtain ⟨Y,hY,rfl⟩ := List.mem_map.mp hX
    exact (discrepancy_commutes D E Y (h Y hY)).exp_right
  exact Units.ext hc.eq

/-- Exact pre-rotation right-angle matching for the actual finite
quotient. D is the discrete action, E the integrated action, and I_q
the common normalization coordinates. The free discrete action D0
is exact under I_q, the integrated action tends to the same D0. -/
theorem discrete_matches_integrated [NormedAlgebra ℚ A] [CompleteSpace A]
    (m : ℕ) (hm : 0<m) (D E D0 : Aˣ) (Xs : List A) (I : ℕ→Aˣ)
    (hD : D^m=1) (hE : E^m=1)
    (h : ∀ X∈Xs,(D:A)*X*(↑D⁻¹:A)=(E:A)*X*(↑E⁻¹:A))
    (hword : (E:A)=(Xs.map NormedSpace.exp).prod)
    (hdisc : ∀ q,(I q)⁻¹*D*I q=D0)
    (hint : Tendsto (fun q=> (↑((I q)⁻¹*E*I q):A)) atTop (𝓝 (D0:A))) :
    D=E := by
  let K : Aˣ := D⁻¹*E
  have hc : Commute K E := discrepancy_commutes_integrated D E Xs h hword
  have hDE : Commute D E := by
    have hd : D=E*K⁻¹ := by simp [K,mul_assoc]
    change D*E=E*D
    rw [hd]
    calc
      _ = E*(K⁻¹*E) := by simp [mul_assoc]
      _ = E*(E*K⁻¹) := by rw [hc.inv_left.eq]
  have hK : K^m=1 := by
    change (D⁻¹*E)^m=1
    rw [hDE.inv_left.mul_pow,inv_pow,hD,hE,inv_one,mul_one]
  have hconv : Tendsto (fun q=> (↑((I q)⁻¹*K*I q):A)) atTop (𝓝 1) := by
    have heq (q : ℕ) :
        (I q)⁻¹*K*I q = ((I q)⁻¹*D*I q)⁻¹*((I q)⁻¹*E*I q) := by
      dsimp [K]
      group
    have hfun : (fun q=> (↑((I q)⁻¹*K*I q):A)) =
        (fun q=> (↑D0⁻¹:A)*(↑((I q)⁻¹*E*I q):A)) := by
      funext q
      rw [heq,hdisc q]
      rfl
    rw [hfun]
    simpa using (tendsto_const_nhds.mul hint :
      Tendsto (fun q=> (↑D0⁻¹:A)*(↑((I q)⁻¹*E*I q):A)) atTop
        (𝓝 ((↑D0⁻¹:A)*(D0:A))))
  have hk := finiteOrder_conjugated_limit hm K hK I hconv
  have hh : D*K=E := by simp [K,mul_assoc]
  simpa [hk] using hh

/-- Literal common finite normalization coordinates, as a conjugation
read on the fixed complete normed algebra. -/
def conjugateRead (I : Aˣ) (X : A) : A := (↑I⁻¹:A)*X*(I:A)

theorem conjugateRead_one (I : Aˣ) : conjugateRead I 1=1 := by
  simp [conjugateRead]

theorem conjugateRead_mul (I : Aˣ) (X Y : A) :
    conjugateRead I (X*Y)=conjugateRead I X*conjugateRead I Y := by
  unfold conjugateRead
  calc
    _ = (((↑I⁻¹:A)*X)*((I:A)*(↑I⁻¹:A)))*Y*(I:A) := by
      simp [mul_assoc]
    _ = _ := by simp [mul_assoc]

theorem conjugateRead_exp [NormedAlgebra ℚ A] [CompleteSpace A] (I : Aˣ) (X : A) :
    conjugateRead I (NormedSpace.exp X)=NormedSpace.exp (conjugateRead I X) :=
  (NormedSpace.exp_units_conj' I X).symm

/-- Exact convergence of the integrated planar word from the actual
per-generator common-reference short limit. Xs,Ys are the same ordered
planar word, with physical and free infinitesimal matrices respectively.
No uniform growing-order convergence is used. -/
theorem integrated_word_free_limit [NormedAlgebra ℚ A] [CompleteSpace A] (I : ℕ→Aˣ)
    {Xs Ys : List A}
    (h : List.Forall₂ (fun X Y =>
      Tendsto (fun q=>conjugateRead (I q) X) atTop (𝓝 Y)) Xs Ys) :
    Tendsto (fun q=>conjugateRead (I q) ((Xs.map NormedSpace.exp).prod))
      atTop (𝓝 ((Ys.map NormedSpace.exp).prod)) := by
  induction h with
  | nil => simp [conjugateRead_one]
  | cons hxy htail ih =>
    simp only [List.map_cons,List.prod_cons,conjugateRead_mul,conjugateRead_exp]
    exact hxy.exp.mul ih

/-- Source-specialized finite discrepancy receiver: the only limiting
operand is the actual original per-generator free short limit in common
coordinates, not a separately asserted full integrated-action limit. -/
theorem discrete_matches_from_actual_generator_limit [NormedAlgebra ℚ A] [CompleteSpace A]
    (m : ℕ) (hm : 0<m) (D E D0 : Aˣ) (Xs Ys : List A) (I : ℕ→Aˣ)
    (hD : D^m=1) (hE : E^m=1)
    (h : ∀ X∈Xs,(D:A)*X*(↑D⁻¹:A)=(E:A)*X*(↑E⁻¹:A))
    (hword : (E:A)=(Xs.map NormedSpace.exp).prod)
    (hfree : (D0:A)=(Ys.map NormedSpace.exp).prod)
    (hdisc : ∀ q,(I q)⁻¹*D*I q=D0)
    (hshort : List.Forall₂ (fun X Y =>
      Tendsto (fun q=>conjugateRead (I q) X) atTop (𝓝 Y)) Xs Ys) :
    D=E := by
  apply discrete_matches_integrated m hm D E D0 Xs I hD hE h hword hdisc
  have hlim := integrated_word_free_limit I hshort
  simpa only [conjugateRead,← hword,← hfree,Units.val_mul] using hlim

end
end ActualPreRotation
#print axioms ActualPreRotation.finiteOrder_near_one
#print axioms ActualPreRotation.finiteOrder_conjugated_limit
#print axioms ActualPreRotation.discrepancy_commutes_integrated
#print axioms ActualPreRotation.discrete_matches_integrated

#print axioms ActualPreRotation.integrated_word_free_limit
#print axioms ActualPreRotation.discrete_matches_from_actual_generator_limit
