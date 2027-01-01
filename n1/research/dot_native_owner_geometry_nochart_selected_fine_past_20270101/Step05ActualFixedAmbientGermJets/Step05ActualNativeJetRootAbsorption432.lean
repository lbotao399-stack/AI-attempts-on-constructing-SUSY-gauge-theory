import Step05ActualNativePhysicalJetPinnedMass432
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Before-period actual transported face tensor root/pinned mass
after absorbing the polynomial path occurrence count into a
fixed fraction of the original old ell exponential price.
The same allowance pays both kinds of root accounting. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix.Norms.L2Operator BigOperators
variable {n m:ℕ}[NeZero n][NeZero m]
local instance jetAbsorbMetric:PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m

def rawTopNativeJetAbsorbRate432(η:ℝ)(k:ℕ):ℝ:=η/(4*((k:ℝ)+1))
def rawTopNativeJetPolyCap432(k:ℕ)(η:ℝ):ℝ:=((2*k+1).factorial:ℝ)*(4/η)^(2*k+1)

theorem rawTopNativeJetPolyAbsorb432(η:ℝ)(hη:0<η)(k:ℕ)(x:ℝ)(hx:0≤x):
    x^(2*k+1)*Real.exp (rawTopNativeJetAbsorbRate432 η k*(k:ℝ)*x)≤
      rawTopNativeJetPolyCap432 k η*Real.exp (η*x/2):=by
  let t:=η*x/4
  let d:=2*k+1
  have ht:0≤t:=by unfold t;positivity
  have hfac:(0:ℝ)<d.factorial:=by positivity
  have hp:t^d/(d.factorial:ℝ)≤Real.exp t:=by apply Real.pow_div_factorial_le_exp <;> assumption
  have hp':t^d≤(d.factorial:ℝ)*Real.exp t:=
    by simpa only [mul_comm] using (div_le_iff₀ hfac).mp hp
  have hxEq:x=(4/η)*t:=by unfold t;field_simp <;> ring
  have hpow:x^d≤(d.factorial:ℝ)*(4/η)^d*Real.exp t:=by
    rw [hxEq,mul_pow]
    exact (mul_le_mul_of_nonneg_left hp' (by positivity)).trans_eq (by ring)
  have hr:rawTopNativeJetAbsorbRate432 η k*(k:ℝ)*x≤t:=by
    unfold rawTopNativeJetAbsorbRate432 t
    have hkk:(k:ℝ)/((k:ℝ)+1)≤1:=(div_le_one (by positivity)).2 (by linarith)
    calc
      _=(η*x/4)*((k:ℝ)/((k:ℝ)+1)):=by field_simp <;> ring
      _≤_:=by simpa using mul_le_mul_of_nonneg_left hkk (by positivity:0≤η*x/4)
  unfold rawTopNativeJetPolyCap432
  change _≤(d.factorial:ℝ)*(4/η)^d*Real.exp (η*x/2)
  calc
    _≤((d.factorial:ℝ)*(4/η)^d*Real.exp t)*Real.exp t:=
      mul_le_mul hpow (Real.exp_le_exp.mpr hr) (Real.exp_nonneg _) (by positivity)
    _=_:=by rw [mul_assoc,←Real.exp_add];congr 2;unfold t;ring

def rawTopNativeJetTensorCap432(k:ℕ)(c:Fin 3):ℝ:=
  (3:ℝ)^k*((2:ℝ)^k/(k.factorial:ℝ))*
    (‖rawTopColorCoeffCLM432 c‖*‖rawTopLieProjectionCLM432‖*
      ((2*((k:ℝ)*rawTopNativePhysicalJetColorCap432))^k/(k.factorial:ℝ)))

local notation "S" => RawTopNativePhysicalJetSlot432 n

theorem rawTopNativePhysicalCovPolarAbsorbedMass432{k:ℕ}(L:ℕ)(hn:n=L*m)(η:ℝ)(hη:0<η)
    (p:List Step)(i j:Fin 4)(c:Fin 3):
    let ρ:=rawTopNativeJetAbsorbRate432 η k
    let BP:=rawTopNativeJetTensorCap432 k c*rawTopNativeJetPolyCap432 k η*Real.exp (2*η)
    (∀x:Site n,∑q:(Fin k→S),
      |rawTopNativePhysicalPolarized432 (fun A=>rawTopPhysicalCovFaceCoeff432 A x p i j k c)
        (fun t=>rawTopNativePhysicalJetBasis432 (q t))| *
      ∏t:Fin k,Real.exp (ρ*dist (nativeCenteredParent (m:=m) L x) (nativeCenteredParent (m:=m) L (q t).1.1))≤
      BP*Real.exp (η*(p.length:ℝ)))∧
    (∀s:Fin k,∀q0:S,(∑x:Site n,∑q:(Fin k→S),if q s=q0 then
      |rawTopNativePhysicalPolarized432 (fun A=>rawTopPhysicalCovFaceCoeff432 A x p i j k c)
        (fun t=>rawTopNativePhysicalJetBasis432 (q t))| *
      ∏t:Fin k,Real.exp (ρ*dist (nativeCenteredParent (m:=m) L x) (nativeCenteredParent (m:=m) L (q t).1.1)) else 0)≤
      BP*Real.exp (η*(p.length:ℝ))):=by
  intro ρ BP
  let len:ℝ:=(p.length:ℝ)+4
  let D:ℝ:=(k:ℝ)*rawTopNativePhysicalJetColorCap432
  let A:=rawTopNativeJetTensorCap432 k c
  let Q:ℝ:=(2:ℝ)^k/(k.factorial:ℝ)*
      (‖rawTopColorCoeffCLM432 c‖*‖rawTopLieProjectionCLM432‖*
        ((((2*p.length+4:ℕ):ℝ)*D)^k/(k.factorial:ℝ)))
  have hρ:0≤ρ:=by unfold ρ rawTopNativeJetAbsorbRate432;positivity
  have hlen:1≤len:=by unfold len;linarith [show (0:ℝ)≤p.length by positivity]
  have hD:0≤D:=mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _=>norm_nonneg _)
  have hQ:0≤Q:=by unfold Q;positivity
  have hA:0≤A:=by unfold A rawTopNativeJetTensorCap432;positivity
  have he:((3*(p.length+4):ℕ):ℝ)^k*Q≤A*len^(2*k):=by
    have hLen:((2*p.length+4:ℕ):ℝ)*D≤(2*D)*len:=by
      unfold len
      push_cast
      nlinarith
    unfold Q A rawTopNativeJetTensorCap432
    change _≤_
    have hPow:=pow_le_pow_left₀ (by positivity:0≤((2*p.length+4:ℕ):ℝ)*D) hLen k
    have hFac:(0:ℝ)<k.factorial:=by positivity
    have h1:((3*(p.length+4):ℕ):ℝ)^k=(3:ℝ)^k*len^k:=by push_cast;rw [mul_pow] <;> rfl
    rw [h1,show 2*k=k+k by omega,pow_add]
    -- Price the true transported coefficient by (2D*len)^k.
    calc
      _≤(3:ℝ)^k*len^k*((2:ℝ)^k/(k.factorial:ℝ)*
        (‖rawTopColorCoeffCLM432 c‖*‖rawTopLieProjectionCLM432‖*
          (((2*D)*len)^k/(k.factorial:ℝ)))):=by
        gcongr
      _=_:=by rw [mul_pow];ring
  have hPoly:len^(2*k+1)*Real.exp (ρ*(k:ℝ)*len)≤rawTopNativeJetPolyCap432 k η*Real.exp (η*len/2):=
    rawTopNativeJetPolyAbsorb432 η hη k len (by linarith)
  have hExp:Real.exp (η*len/2)≤Real.exp (2*η)*Real.exp (η*(p.length:ℝ)):=by
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    unfold len
    nlinarith [mul_nonneg hη.le (Nat.cast_nonneg p.length)]
  have hRootBound:((3*(p.length+4):ℕ):ℝ)^k*Q*(Real.exp (ρ*((p.length+4:ℕ):ℝ)))^k≤
      BP*Real.exp (η*(p.length:ℝ)):=by
    change _≤_
    rw [show ((p.length+4:ℕ):ℝ)=len by unfold len;push_cast;rfl,←Real.exp_nat_mul]
    have he':len^(2*k)≤len^(2*k+1):=pow_le_pow_right₀ hlen (by omega)
    calc
      _≤(A*len^(2*k))*Real.exp (ρ*(k:ℝ)*len):=by
        rw [show (k:ℝ)*(ρ*len)=ρ*(k:ℝ)*len by ring]
        exact mul_le_mul_of_nonneg_right he (Real.exp_nonneg _)
      _≤A*(len^(2*k+1)*Real.exp (ρ*(k:ℝ)*len)):=by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he' (Real.exp_nonneg _)) hA
      _≤A*(rawTopNativeJetPolyCap432 k η*Real.exp (η*len/2)):=mul_le_mul_of_nonneg_left hPoly hA
      _≤_:=by
        have hpoly:0≤rawTopNativeJetPolyCap432 k η:=by unfold rawTopNativeJetPolyCap432;positivity
        calc
          A*(rawTopNativeJetPolyCap432 k η*Real.exp (η*len/2))=
              (A*rawTopNativeJetPolyCap432 k η)*Real.exp (η*len/2):=by ring
          _≤(A*rawTopNativeJetPolyCap432 k η)*(Real.exp (2*η)*Real.exp (η*(p.length:ℝ))):=
            mul_le_mul_of_nonneg_left hExp (mul_nonneg hA hpoly)
          _=BP*Real.exp (η*(p.length:ℝ)):=by unfold A BP;ring
  have hPinnedBound:len*(((3*(p.length+4):ℕ):ℝ)^k*Q*(Real.exp (ρ*len))^k)≤
      BP*Real.exp (η*(p.length:ℝ)):=by
    rw [←Real.exp_nat_mul,show (k:ℝ)*(ρ*len)=ρ*(k:ℝ)*len by ring]
    calc
      _≤len*((A*len^(2*k))*Real.exp (ρ*(k:ℝ)*len)):=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (Real.exp_nonneg _)) (by linarith)
      _=A*(len^(2*k+1)*Real.exp (ρ*(k:ℝ)*len)):=by rw [pow_succ];ring
      _≤A*(rawTopNativeJetPolyCap432 k η*Real.exp (η*len/2)):=mul_le_mul_of_nonneg_left hPoly hA
      _≤_:=by
        have hpoly:0≤rawTopNativeJetPolyCap432 k η:=by unfold rawTopNativeJetPolyCap432;positivity
        calc
          A*(rawTopNativeJetPolyCap432 k η*Real.exp (η*len/2))=
              (A*rawTopNativeJetPolyCap432 k η)*Real.exp (η*len/2):=by ring
          _≤(A*rawTopNativeJetPolyCap432 k η)*(Real.exp (2*η)*Real.exp (η*(p.length:ℝ))):=
            mul_le_mul_of_nonneg_left hExp (mul_nonneg hA hpoly)
          _=BP*Real.exp (η*(p.length:ℝ)):=by unfold A BP;ring
  refine ⟨?_,?_⟩
  · intro x
    exact (rawTopNativePhysicalCovPolarRootMass432 (k:=k) L hn ρ hρ x p i j c).trans hRootBound
  · intro s q0
    apply (rawTopNativePhysicalCovPolarPinnedMass432 (k:=k) L hn ρ hρ p i j c s q0).trans
    change ((p.length+4:ℕ):ℝ)*(((3*(p.length+4):ℕ):ℝ)^k*Q*(Real.exp (ρ*((p.length+4:ℕ):ℝ)))^k)≤_
    rw [show ((p.length+4:ℕ):ℝ)=len by unfold len;push_cast <;> rfl]
    exact hPinnedBound

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeJetPolyAbsorb432
#print axioms Step17Source.Occupied.Marked.rawTopNativePhysicalCovPolarAbsorbedMass432
