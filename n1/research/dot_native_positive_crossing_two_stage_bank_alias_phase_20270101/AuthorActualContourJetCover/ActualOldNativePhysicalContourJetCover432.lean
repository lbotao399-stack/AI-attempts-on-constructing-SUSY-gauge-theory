import ActualOldNativePhysicalEndpointMass432
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Exponential
/-! The actual original finite cut coefficient with an arbitrary fixed
external mark order. The lift, hit and cut tests are geometric constants.
The true path jet, Fourier coefficient and all lift multiplicities
remain in the same honest positive cover. The exponential reserve pays
the polynomial length moment before the periods. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix ContDiff
local instance (p:Prop):Decidable p:=Classical.propDecidable p
variable {E:Type}[NormedAddCommGroup E][NormedSpace ℝ E]
variable {n:ℕ}[NeZero n]

theorem actualOldNativeCutContourJetCover432
    (U:E→Config n)(s:E)(x:Site n)(R k:ℕ)
    (c H J:LiftVector→ℝ)(p:LiftVector→List Step)(hit:LiftVector→Prop)
    (a b:Fin 3)(hH:Summable (fun z=>H z*J z))(h0:∀z,0≤H z)
    (hJ:∀z,0≤J z)(hc:∀z,|c z|≤H z)
    (hpath:∀z,ContDiffAt ℝ k (fun v=>gaugeTransportEntry (U v) x (p z) a b) s)
    (hjet:∀z,‖iteratedFDeriv ℝ k (fun v=>gaugeTransportEntry (U v) x (p z) a b) s‖≤J z):
    ‖iteratedFDeriv ℝ k (fun v:E=>∑u:Fin 4→Fin (2*R+1),let z:=boundedLiftVector R u
      if hit z then if (p z).length≤R then c z*gaugeTransportEntry (U v) x (p z) a b else 0 else 0) s‖
    ≤∑'z:LiftVector,if hit z then H z*J z else 0:=by
  classical
  let Q:LiftVector→ℝ:=fun z=>if hit z then H z*J z else 0
  have hQ0:∀z,0≤Q z:=by
    intro z
    dsimp [Q]
    split
    · exact mul_nonneg (h0 z) (hJ z)
    · exact le_rfl
  have hQ:Summable Q:=Summable.of_nonneg_of_le hQ0
    (fun z=>by
      dsimp [Q]
      split
      · exact le_rfl
      · exact mul_nonneg (h0 z) (hJ z)) hH
  let f: (Fin 4→Fin (2*R+1))→E→ℝ:=fun u v=>
    let z:=boundedLiftVector R u
    if hit z then if (p z).length≤R then c z*gaugeTransportEntry (U v) x (p z) a b else 0 else 0
  have hf:∀u,ContDiffAt ℝ k (f u) s:=by
    intro u
    let z:=boundedLiftVector R u
    change ContDiffAt ℝ k (fun v=>if hit z then if (p z).length≤R then
      c z*gaugeTransportEntry (U v) x (p z) a b else 0 else 0) s
    by_cases h:hit z <;> by_cases hp:(p z).length≤R <;>
      simp only [h,hp,if_true,if_false] <;> first
        | exact contDiffAt_const
        | exact contDiffAt_const.mul (hpath z)
  have hb:∀u,‖iteratedFDeriv ℝ k (f u) s‖≤Q (boundedLiftVector R u):=by
    intro u
    let z:=boundedLiftVector R u
    change ‖iteratedFDeriv ℝ k (fun v=>if hit z then if (p z).length≤R then
      c z*gaugeTransportEntry (U v) x (p z) a b else 0 else 0) s‖≤Q z
    by_cases h:hit z
    · by_cases hp:(p z).length≤R
      · simp only [Q,h,hp,if_true]
        change ‖iteratedFDeriv ℝ k (fun v=>c z • gaugeTransportEntry (U v) x (p z) a b) s‖≤_
        rw [iteratedFDeriv_const_smul_apply' (hpath z),norm_smul,Real.norm_eq_abs]
        exact mul_le_mul (hc z) (hjet z) (norm_nonneg _) (h0 z)
      · simp only [h,hp,if_true,if_false]
        by_cases hk:k=0
        · subst k; simp [Q,h,norm_iteratedFDeriv_zero,mul_nonneg (h0 z) (hJ z)]
        · rw [iteratedFDeriv_const_of_ne hk];simpa using hQ0 z
    · simp only [h,Q,if_false]
      by_cases hk:k=0
      · subst k;simp [norm_iteratedFDeriv_zero]
      · rw [iteratedFDeriv_const_of_ne hk];simp
  change ‖iteratedFDeriv ℝ k (fun v:E=>∑u,f u v) s‖≤_
  rw [iteratedFDeriv_fun_sum_apply (fun u _=>hf u)]
  calc
    _≤∑u,‖iteratedFDeriv ℝ k (f u) s‖:=norm_sum_le _ _
    _≤∑u,Q (boundedLiftVector R u):=Finset.sum_le_sum (fun u _=>hb u)
    _≤_:=actualOldNativeRegisteredFiniteCoverPositiveSum432 Q hQ0 hQ R

theorem actualOldNativeContourLengthMoment432(η r:ℝ)(hη:0<η)(hr:0≤r)(k:ℕ):
    r^k * Real.exp (-2*η*r) ≤ (k.factorial:ℝ)/η^k * Real.exp (-η*r):=by
  have hk:0<(k.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos k
  have hp:0<η^k:=pow_pos hη _
  have h:=Real.pow_div_factorial_le_exp (x:=η*r) (mul_nonneg hη.le hr) k
  have h1:(η*r)^k≤Real.exp (η*r)*(k.factorial:ℝ):=(div_le_iff₀ hk).mp h
  rw [mul_pow] at h1
  have h2:r^k≤(k.factorial:ℝ)/η^k * Real.exp (η*r):=by
    have hh:r^k≤(Real.exp (η*r)*(k.factorial:ℝ))/η^k:=
      (le_div_iff₀ hp).mpr (by simpa [mul_comm] using h1)
    convert hh using 1 <;> ring
  calc
    _≤((k.factorial:ℝ)/η^k * Real.exp (η*r))*Real.exp (-2*η*r):=
      mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)
    _=_:=by rw [mul_assoc,←Real.exp_add];congr 2;ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCutContourJetCover432
#print axioms Step17Source.Occupied.Marked.actualOldNativeContourLengthMoment432
