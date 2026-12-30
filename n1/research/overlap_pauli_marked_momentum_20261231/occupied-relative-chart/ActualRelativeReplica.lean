import ActualRelativeCrossingBound
import ActualRootTreeCorrelation

/-! The literal odd-root replica on the actual constrained tree slice.
Relative compact-group coordinates use exact product left Haar; no
Gaussian approximation nor hypothetical new coarse input is invoked. -/
namespace Step17Source.Occupied.HardTwo
noncomputable section
open Classical Matrix Complex MeasureTheory
open scoped BigOperators Matrix.Norms.L2Operator
variable (N : ℕ+)

/-- The actual cell-internal replica link is one; a positive crossing
link carries the literal same coarse V at its cell's root. -/
def replicaValue (V : Paper.GaugeField N) (e : FineLink N) : Paper.SU2 :=
  let p := cellEncode N e.1
  if p.2 e.2=0 then 1 else V (p.1,e.2)

def replicaFree (V : Paper.GaugeField N) (e : FreeIndex N) : Paper.SU2 :=
  replicaValue N V e.val.val

theorem replicaValue_cell (V : Paper.GaugeField N) (x : Paper.Lattice N) (d : Bits) (i : Fin 4) :
    replicaValue N V (cellDecode N (x,d),i)=(if d i=0 then 1 else V (x,i)) := by
  unfold replicaValue
  rw [encode_decode]

/-- The exact field reconstructed at the replica has the desired value
on ALL actual fine edges, including root tree links and solved second
links that were eliminated from the raw free roster. -/
theorem actual_replica_slice (V : Paper.GaugeField N) (e : FineLink N) :
    treeSlice N (replicaFree N V) V e=replicaValue N V e := by
  by_cases hs : e∈SecondRange N
  · obtain ⟨q,rfl⟩ := hs
    rcases q with ⟨x,i⟩
    rw [treeSlice_at_second]
    change V (x,i)=replicaValue N V (Paper.fineSite x+Paper.unitStep i,i)
    rw [←decode_only N x i,replicaValue_cell]
    simp [onlyDigit,setDigit]
  · by_cases ht : rootTree N e
    · rw [treeSlice_at_tree N _ _ e ht]
      rcases e with ⟨y,i⟩
      let p := cellEncode N y
      have hy : cellDecode N p = y := decode_encode N y
      have he : rootTree N (cellDecode N (p.1,p.2),i) := by
        change rootTree N (cellDecode N p,i)
        rwa [hy]
      have hbit := ((decode_tree_iff N p.1 p.2 i).mp he).1
      rw [←hy,show cellDecode N p=cellDecode N (p.1,p.2) from rfl,replicaValue_cell,if_pos hbit]
    · let f : FreeIndex N := ⟨⟨e,hs⟩,ht⟩
      change treeSlice N (replicaFree N V) V f.val.val=replicaFree N V f
      exact treeSlice_at_free N _ _ f

/-- Relative free group coordinate Y is right of the actual replica
F=r(V)Y. Product Haar transports EXACTLY, not merely locally. -/
def relativeFree (V : Paper.GaugeField N) : FreeField N ≃ᵐ FreeField N where
  toEquiv := {
    toFun := fun Y e=>replicaFree N V e*Y e
    invFun := fun F e=>(replicaFree N V e)⁻¹*F e
    left_inv := fun Y=>funext fun e=>by simp
    right_inv := fun F=>funext fun e=>by simp }
  measurable_toFun := measurable_pi_iff.mpr fun e=>measurable_const.mul (measurable_pi_apply e)
  measurable_invFun := measurable_pi_iff.mpr fun e=>measurable_const.mul (measurable_pi_apply e)

theorem relativeFree_preserving (V : Paper.GaugeField N) :
    MeasurePreserving (relativeFree N V) (freeMeasure N) (freeMeasure N) := by
  change MeasurePreserving (fun Y : FreeField N=>fun e=>replicaFree N V e*Y e) _ _
  exact measurePreserving_pi (fun _ : FreeIndex N=>Paper.haar) (fun _=>Paper.haar)
    (f:=fun e y=>replicaFree N V e*y) (fun e=>measurePreserving_mul_left Paper.haar _)

def relativeSlice (V : Paper.GaugeField N) (Y : FreeField N) : Paper.GaugeField (N*2) :=
  treeSlice N (relativeFree N V Y) V

theorem relativeSlice_coarse (V : Paper.GaugeField N) (Y : FreeField N) :
    Paper.fermionLinks (relativeSlice N V Y)=V :=
  hardTwo_inverse_coarse N _ V

theorem relativeSlice_tree (V : Paper.GaugeField N) (Y : FreeField N) :
    TreeFixed N (relativeSlice N V Y) :=
  treeSlice_fixed N _ _

theorem relativeSlice_free (V : Paper.GaugeField N) (Y : FreeField N)
    (e : FreeIndex N) :
    relativeSlice N V Y e.val.val=replicaFree N V e*Y e :=
  treeSlice_at_free N _ _ e

/-- Main uniform supported-cap supplier: every actual relative compact
free coordinate has small chord when actual fine plaquettes are small.
The cap is independent of V, N, topology, and absolute raw link sizes. -/
theorem actual_relative_chord_cap (V : Paper.GaugeField N) (Y : FreeField N)
    (ε : ℝ) (hε : 0≤ε) (hcap : FineCap N (relativeSlice N V Y) ε)
    (e : FreeIndex N) :
    Paper.size (Y e)≤21*ε := by
  let p := cellEncode N e.val.val.1
  let i := e.val.val.2
  have he : (cellDecode N (p.1,p.2),i)=e.val.val := by
    change (cellDecode N p,e.val.val.2)=_
    rw [show cellDecode N p=e.val.val.1 from decode_encode N _]
  have hv : replicaFree N V e = (if p.2 i=0 then 1 else V (p.1,i)) := by
    unfold replicaFree
    rw [←he,replicaValue_cell]
  have hY := relativeSlice_free N V Y e
  by_cases hb : p.2 i=0
  · have hi := interior_chord N _ (relativeSlice_tree N V Y) ε hε hcap p.1 p.2 i hb
    rw [he,hY,hv,if_pos hb,one_mul] at hi
    linarith
  · have hbit : p.2 i=1 := by
      by_contra hh
      exact hb (digit_ne_one_zero p.2 i hh)
    have hc := crossing_chord N _ (relativeSlice_tree N V Y) ε hε hcap p.1 p.2 i hbit
    rw [he,hY,hv,if_neg hb,relativeSlice_coarse,Paper.size_conj] at hc
    exact hc

/-- An exact compact-group Haar integral around the actual replica, at
each fixed coarse V; can be applied to full interacting weighted reads. -/
theorem relativeSlice_read (V : Paper.GaugeField N) (q : Paper.GaugeField (N*2)→ℂ) :
    (∫ F,q (treeSlice N F V) ∂freeMeasure N)=
      ∫ Y,q (relativeSlice N V Y) ∂freeMeasure N :=
  ((relativeFree_preserving N V).integral_comp' (fun F=>q (treeSlice N F V))).symm

end
end Step17Source.Occupied.HardTwo
