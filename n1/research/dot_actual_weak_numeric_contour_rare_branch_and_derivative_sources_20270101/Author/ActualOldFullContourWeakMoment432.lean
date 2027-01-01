import ActualOldMixedWeakCutRowColumn432
import ActualOldPhysicalFourierMomentCap432
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Complete lifted four-dimensional exponential moments, not
finite cut only. Every finite set fits a genuine bounded integer
cube. Use actual positive contour coefficient bank to pay both
short weak path and omitted long labels. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeCanonicalLiftPath851
noncomputable section
open scoped BigOperators

theorem actualOldFullLiftGeom432(η:ℝ)(hη:0<η):
    Summable (fun z:LiftVector=>Real.exp (-η*((canonicalRoute z).length:ℝ)))∧
    (∑'z:LiftVector,Real.exp (-η*((canonicalRoute z).length:ℝ)))≤actualOldGeometricRootCap432 η:=by
  classical
  let f:=fun z:LiftVector=>Real.exp (-η*((canonicalRoute z).length:ℝ))
  have hf:0≤f:=fun _=>Real.exp_nonneg _
  have hb:∀s:Finset LiftVector,(∑z∈s,f z)≤actualOldGeometricRootCap432 η:=by
    intro s
    let R:=∑ z∈s,∑i:Fin 4,(z i).natAbs
    have hSub:s⊆Finset.univ.image (boundedLiftVector R):=by
      intro z hz
      have hm:∀i,(z i).natAbs≤R:=by
        intro i
        exact (Finset.single_le_sum (fun j _=>Nat.zero_le _) (Finset.mem_univ i)).trans
          (Finset.single_le_sum (fun w _=>Nat.zero_le _) hz)
      obtain ⟨u,hu⟩:=actualOldBoundedLiftSurjOnCube432 R z hm
      exact Finset.mem_image.mpr ⟨u,Finset.mem_univ _,hu⟩
    calc
      _≤∑z∈Finset.univ.image (boundedLiftVector R),f z:=
        Finset.sum_le_sum_of_subset_of_nonneg hSub (fun z _ _=>hf z)
      _=∑u:Fin 4→Fin (2*R+1),f (boundedLiftVector R u):=by
        rw [Finset.sum_image (fun x _ y _ h=>boundedLiftVector_injective R h)]
      _≤_:=actualOldFourDimLiftGeom432 R η hη
  exact ⟨summable_of_sum_le hf hb,tsum_le_of_sum_le hf hb⟩

theorem actualOldGeneralExponentialPathDifferenceCap432
    (η K A0 B0:ℝ)(hη:0<η)(hK:0≤K)(hA:0≤A0)(hB:0≤B0)
    (ℓ:LiftVector→ℕ)(bound:∀z,(ℓ z:ℝ)≤A0*(canonicalRoute z).length+B0)
    (f:LiftVector→ℝ)(hf:∀z,0≤f z)(hc:∀z,f z≤K*Real.exp (-η*((canonicalRoute z).length:ℝ)))
    (R:ℕ)(δ:ℝ)(hδ:0≤δ)(hApos:0<A0):
    let w:=fun z=>f z*(if ℓ z≤R then 2*(ℓ z:ℝ)*δ else 2)
    Summable w∧(∑'z,w z)≤
      2*K*(δ*(2*A0/η+B0)+Real.exp (-(η/2)*((R:ℝ)-B0)/A0))*
        actualOldGeometricRootCap432 (η/2):=by
  dsimp only
  let C:=2*K*(δ*(2*A0/η+B0)+Real.exp (-(η/2)*((R:ℝ)-B0)/A0))
  let g:=fun z:LiftVector=>Real.exp (-(η/2)*((canonicalRoute z).length:ℝ))
  have hgeom:=actualOldFullLiftGeom432 (η/2) (by positivity)
  have hC:0≤C:=by unfold C;positivity
  have hpoint:∀z,f z*(if ℓ z≤R then 2*(ℓ z:ℝ)*δ else 2)≤C*g z:=by
    intro z
    let t:ℝ:=(canonicalRoute z).length
    have ht:0≤t:=by positivity
    have hexp:0<Real.exp (η*t/2):=Real.exp_pos _
    have hlin: t*Real.exp (-(η/2)*t)≤2/η:=by
      have h1:η*t/2≤Real.exp (η*t/2):=by linarith [Real.add_one_le_exp (η*t/2)]
      rw [←Real.exp_neg]
      apply (le_div_iff₀ hexp).2
      rw [div_eq_mul_inv,←mul_assoc]
      have hsc:η⁻¹*(η*t)=t:=by field_simp [hη.ne']
      nlinarith [mul_le_mul_of_nonneg_left h1 (show 0≤2/η by positivity)]
    have hweak:(ℓ z:ℝ)*Real.exp (-(η/2)*t)≤2*A0/η+B0:=by
      have h0:=mul_le_mul_of_nonneg_right (bound z) (Real.exp_nonneg (-(η/2)*t))
      have hE:Real.exp (-(η/2)*t)≤1:=Real.exp_le_one_iff.mpr (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left hlin hA,mul_le_mul_of_nonneg_left hE hB]
    by_cases hz:ℓ z≤R
    · rw [if_pos hz]
      calc
        _≤K*Real.exp (-η*t)*(2*(ℓ z:ℝ)*δ):=
          mul_le_mul_of_nonneg_right (hc z) (by positivity)
        _=2*K*δ*((ℓ z:ℝ)*Real.exp (-(η/2)*t))*g z:=by
          unfold g t;rw [←Real.exp_add]; ring
        _≤C*g z:=by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
          dsimp [C]
          nlinarith [mul_le_mul_of_nonneg_left hweak (show 0≤2*K*δ by positivity)]
    · rw [if_neg hz]
      have htR:((R:ℝ)-B0)/A0<t:=by
        apply (div_lt_iff₀ hApos).2
        have hq:(R:ℝ)<ℓ z:=by exact_mod_cast lt_of_not_ge hz
        linarith [bound z]
      have he:Real.exp (-(η/2)*t)≤Real.exp (-(η/2)*((R:ℝ)-B0)/A0):=
        Real.exp_le_exp.mpr (by
          have hh:=mul_le_mul_of_nonneg_left htR.le (show 0≤η/2 by positivity)
          ring_nf at hh ⊢
          linarith)
      calc
        _≤K*Real.exp (-η*t)*2:=mul_le_mul_of_nonneg_right (hc z) (by norm_num)
        _=2*K*Real.exp (-(η/2)*t)*g z:=by unfold g t;rw [←Real.exp_add];ring
        _≤C*g z:=by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
          dsimp [C]
          nlinarith [mul_le_mul_of_nonneg_left he (show 0≤2*K by positivity)]
  have hw:Summable (fun z=>f z*(if ℓ z≤R then 2*(ℓ z:ℝ)*δ else 2)):=by
    apply Summable.of_norm_bounded (hgeom.1.mul_left C)
    intro z
    have hn:0≤(f z)*(if ℓ z≤R then 2*(ℓ z:ℝ)*δ else 2):=by split <;> positivity
    simpa [Real.norm_eq_abs,abs_of_nonneg hn] using hpoint z
  refine ⟨hw,?_⟩
  calc
    _≤∑'z,C*g z:=tsum_le_tsum hpoint hw (hgeom.1.mul_left C)
    _=C*(∑'z,g z):=tsum_mul_left
    _≤_:=mul_le_mul_of_nonneg_left hgeom.2 hC

end
end Step17Source.Occupied.Marked
