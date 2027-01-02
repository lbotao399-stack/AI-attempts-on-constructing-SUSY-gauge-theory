import ActualEvenFee
import ActualEvenContourHues
import YM.CF.Vp929.Pre.Pausing
/- Generic Fee continuation on a pair-published market. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 24000
set_option linter.unusedSectionVars false
noncomputable section
namespace YM.CF.Py.Rate
open Function NormedSpace Filter Metric Finset MeasureTheory
open Lattice Wilson RG Push.AbsoluteSums Trees Cube
open Mew Lat Spire Paige Vault Phase Fock Tulip Pastry
open Nor Larch Vow Salt Ione Jet Skye Scree
open YM.CF.Vow.EvenSource YM.CF.Larch.EvenSource
open scoped Topology ContDiff BigOperators Matrix MatrixOrder Kronecker Classical Matrix.Norms.L2Operator
open scoped Mew
variable {m:Side}{p:BudgetPoint}{u d h a b:ℝ}{F:Pax m}{f:Pair (Pax m)} {T:Set ℂ}{A:ℂ→Pair (Pax m)}

lemma plusXEven (g:Both (fun x=>MonoEvenQ p h u x b) f) :
    Both (fun x=>MonoEvenQ p h u x (b+b)) (Pair.plus f,Pair.minus f):=by
  have H:=g.1
  have J:MonoEvenQ p h u (Complex.I • f.2) b:= by
    simpa only [Complex.norm_I,one_mul] using MonoEvenQ.scale g.2 Complex.I
  exact ⟨MonoEvenQ.add H J,MonoEvenQ.sub H J⟩

lemma monoEvenJoin {G H:Pax m}{c:ℝ}
    (g:MonoEvenQ p h u G c)(k:MonoEvenQ p h u H c):
    Both (fun x=>MonoEvenQ p h u x c) (Pair.cat G H):=by
  have hv:(2:ℝ)⁻¹*(c+c)=c:=by ring
  have hp:=(g.sub k).scale ((2*Complex.I)⁻¹)
  have h0:=(g.add k).scale (2:ℂ)⁻¹
  rw [norm_inv,norm_mul,Complex.norm_I,mul_one,show ‖(2:ℂ)‖=(2:ℝ) from by norm_num,hv] at hp
  rw [norm_inv,show ‖(2:ℂ)‖=(2:ℝ) from by norm_num,hv] at h0
  exact ⟨h0,hp⟩

variable (q:FeeBook p.B b d) (h':1≤h)(v:0≤u)
include q h' v
lemma giveEarnsEven (g:Both (fun x=>MonoEvenQ p h (u+d) x (b/2)) f) :
    Both (fun x=>MonoEvenQ p h u x (ticket_f p.B b d)) (give_X p f):=by
  obtain ⟨A,Z⟩:=plusXEven g
  rw [add_halves] at A Z
  exact monoEvenJoin (q.feeEven v h' A) (q.feeEven v h' Z)

lemma giveShowsEven
    (pA:∀ z∈T,Both (fun x=>MonoEvenQ p h (u+d) x (b/2)) (A z))
    (hT:IsOpen T)(e:Census T A):
    Census T (fun z=>give_X p (A z)):=by
  have hm z hz: Both (fun x=>MonoEvenQ p h (u+d) x b)
      (Pair.plus (A z),Pair.minus (A z)):=add_halves b ▸ plusXEven (pA z hz)
  exact Census.recombine
    (q.analyticEven v h' hT _ (fun z hz=>(hm _ hz).1) (e.plus_curve))
    (q.analyticEven v h' (hT.preimage Complex.continuous_conj) _
      (fun z hz=>(hm _ hz).2) e.minus_curve)
end YM.CF.Py.Rate
