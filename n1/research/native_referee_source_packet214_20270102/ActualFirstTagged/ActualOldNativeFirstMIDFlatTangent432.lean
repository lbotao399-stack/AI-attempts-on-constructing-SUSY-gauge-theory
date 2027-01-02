import ActualOldNativeFirstSignedRawMIDRead432
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
/-! Actual hard-two MID tangent: both literal stored raw halves enter
once, with the genuine positive hard order. At the raw flat chart the
derivative is their sum, not an independently chosen soft tangent. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex
open XuGap XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualSU2HaarU01 (mat)
open scoped BigOperators Matrix
noncomputable section
variable (N:ℕ+)(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable (V:ℝ→Paper.GaugeField (N*2))
variable (A:Link (N*2).val→Matrix (Fin 2) (Fin 2) ℂ)
def actualFirstMIDFlatTangent432(e:Link N.val):Matrix (Fin 2) (Fin 2) ℂ:=
  let x:Site (N*2).val:=(siteEquiv (N*2) cutF).symm (Paper.fineSite (siteEquiv N cutN e.1))
  A (x,e.2)+A (advance x e.2,e.2)
theorem actualFirstMIDFlatTangentRead432(e:Link N.val)(i j:Fin 2)
    (h0:∀l,sourceConfig (N*2) cutF (V 0) l=1)
    (hA:∀l a b,HasDerivAt (fun t:ℝ=>mat (sourceConfig (N*2) cutF (V t) l) a b) (A l a b) 0):
    HasDerivAt (fun t:ℝ=>mat (actualFirstRawMIDConfig432 N cutN (V t) e) i j)
      (actualFirstMIDFlatTangent432 N cutF cutN A e i j) 0:=by
  let x:Site (N*2).val:=(siteEquiv (N*2) cutF).symm (Paper.fineSite (siteEquiv N cutN e.1))
  let f:ℝ→Matrix (Fin 2) (Fin 2) ℂ:=fun t=>mat (sourceConfig (N*2) cutF (V t) (x,e.2))
  let g:ℝ→Matrix (Fin 2) (Fin 2) ℂ:=fun t=>mat (sourceConfig (N*2) cutF (V t) (advance x e.2,e.2))
  have hfg:(fun t:ℝ=>mat (actualFirstRawMIDConfig432 N cutN (V t) e) i j)=
      fun t:ℝ=>∑k:Fin 2,f t i k*g t k j:=by
    funext t
    rw [actualFirstMIDNativeLinkRead432 N cutF cutN (V t) e]
    change (f t*g t) i j=_
    rfl
  rw [hfg]
  have hf: f 0=1:=by
    dsimp [f]
    rw [h0] <;> rfl
  have hg: g 0=1:=by
    dsimp [g]
    rw [h0] <;> rfl
  have hd:HasDerivAt (fun t:ℝ=>∑k:Fin 2,f t i k*g t k j)
      (∑k:Fin 2,(A (x,e.2) i k*g 0 k j+f 0 i k*A (advance x e.2,e.2) k j)) 0:=by
    apply HasDerivAt.fun_sum
    intro k hk
    exact (hA (x,e.2) i k).mul (hA (advance x e.2,e.2) k j)
  have he:(∑k:Fin 2,(A (x,e.2) i k*g 0 k j+f 0 i k*A (advance x e.2,e.2) k j))=
      actualFirstMIDFlatTangent432 N cutF cutN A e i j:=by
    rw [hf,hg]
    change (∑k:Fin 2,(A (x,e.2) i k*(1:Matrix (Fin 2) (Fin 2) ℂ) k j+
        (1:Matrix (Fin 2) (Fin 2) ℂ) i k*A (advance x e.2,e.2) k j))=
      (A (x,e.2)+A (advance x e.2,e.2)) i j
    rw [Finset.sum_add_distrib]
    change (A (x,e.2)*(1:Matrix (Fin 2) (Fin 2) ℂ)) i j+((1:Matrix (Fin 2) (Fin 2) ℂ)*A (advance x e.2,e.2)) i j=_
    simp
  rw [←he]
  exact hd
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstMIDFlatTangentRead432
