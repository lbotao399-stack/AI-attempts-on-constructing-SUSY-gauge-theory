import ActualRootTreeHaar

/-! The literal periodic odd-root 16-site cell and relative coordinates. -/
namespace Step17Source.Occupied.HardTwo
noncomputable section
open Classical Matrix Complex MeasureTheory
variable (N : ℕ+)

abbrev Bits := Fin 4 → Fin 2

def cellEncode (y : Paper.Lattice (N*2)) : Paper.Lattice N × Bits :=
  (fun j=>(((rootRelative N y j).val/2:ℕ):ZMod N.val),
   fun j=>⟨(rootRelative N y j).val%2,Nat.mod_lt _ (by decide)⟩)

def cellDecode (p : Paper.Lattice N×Bits) : Paper.Lattice (N*2) :=
  fun j=>((2*(p.1 j).val+(p.2 j).val+1:ℕ):ZMod (N*2:ℕ+).val)

theorem relative_decode_val (p : Paper.Lattice N×Bits) (j : Fin 4) :
    (rootRelative N (cellDecode N p) j).val=2*(p.1 j).val+(p.2 j).val := by
  change (((2*(p.1 j).val+(p.2 j).val+1:ℕ):ZMod (N*2:ℕ+).val)-1).val=_
  rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  apply ZMod.val_natCast_of_lt
  have h := ZMod.val_lt (p.1 j)
  have h' := (p.2 j).isLt
  change 2*(p.1 j).val+(p.2 j).val<N.val*2
  omega

theorem encode_decode (p : Paper.Lattice N×Bits) :
    cellEncode N (cellDecode N p)=p := by
  apply Prod.ext
  · funext j
    change ((((rootRelative N (cellDecode N p) j).val/2:ℕ)):ZMod N.val)=p.1 j
    rw [relative_decode_val]
    have h : (2*(p.1 j).val+(p.2 j).val)/2=(p.1 j).val := by
      have h' := (p.2 j).isLt
      omega
    rw [h,ZMod.natCast_zmod_val]
  · funext j
    apply Fin.ext
    change (rootRelative N (cellDecode N p) j).val%2=(p.2 j).val
    rw [relative_decode_val]
    have h := (p.2 j).isLt
    omega

theorem decode_encode (y : Paper.Lattice (N*2)) :
    cellDecode N (cellEncode N y)=y := by
  funext j
  let r := (rootRelative N y j).val
  have he : r<N.val*2 := ZMod.val_lt _
  have hc : (((r/2:ℕ):ZMod N.val)).val=r/2 := by
    apply ZMod.val_natCast_of_lt
    omega
  change ((2*((((r/2:ℕ):ZMod N.val))).val+r%2+1:ℕ):ZMod (N*2:ℕ+).val)=y j
  rw [hc,show 2*(r/2)+r%2=r by omega,Nat.cast_add,Nat.cast_one]
  change ((rootRelative N y j).val:ZMod (N*2:ℕ+).val)+1=y j
  rw [ZMod.natCast_zmod_val]
  change y j-1+1=y j
  exact sub_add_cancel _ _

def actualCellEquiv : Paper.Lattice (N*2) ≃ Paper.Lattice N × Bits :=
  ⟨cellEncode N,cellDecode N,decode_encode N,encode_decode N⟩


end
end Step17Source.Occupied.HardTwo
