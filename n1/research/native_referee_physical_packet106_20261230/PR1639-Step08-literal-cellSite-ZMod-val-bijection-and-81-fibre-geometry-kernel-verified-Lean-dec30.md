Exact pinned Lean4.32 trust-zero warningsAsError, compiled clean olean three standard-three-axiom reports. Minimal geometry kernel copies exact author's Transport.shift=[0,1,-1], cellSite formula 3 val(x)+1+shift mod 3N on same PNat/ZMod lattice. Proves exact representative val=3 val(x)+centered digit, injective/bijective, literal owner fibres card81. Actual author import wrapper still separate (direct heavy Transport replay timed out); no native claim row identification yet. Exact source and log:
65bce32e654566525d2570b0f31d95a7554b705f976208711445c980f46a7cfc  t06-uv20/donor/Step08LiteralCellGeometryKernel.lean
6475eebe3eadbeb43e48b79b1420481b05a12925b0694c644eca03bcd57832ed  t06-uv20/donor/Step08LiteralCellGeometryKernel.olean
e4b4328763cf4d4c9f0df1f81386f52b361aa506c92c75567733a6b2d3b188e9  t06-uv20/donor/step08-literal-cell-geometry-kernel-replay.log
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic
namespace LiteralCellGeometry
noncomputable section
abbrev Lattice (N : ℕ+) := Fin 4 → ZMod N.val
variable {N : ℕ+}
def shift : Fin 3 → ℤ := ![0,1,-1]
def cellSite (x : Lattice N) (d : Fin 4 → Fin 3) : Lattice (N*3) :=
  fun i => ((3*(x i).val+1+shift (d i) : ℤ) : ZMod (N*3 : ℕ+).val)
def centeredCellDigit : Fin 3 → Fin 3 := ![1,2,0]

theorem centeredCellDigit_shift (d : Fin 3) :
    ((centeredCellDigit d).val : ℤ)=1+shift d := by
  fin_cases d <;> norm_num [centeredCellDigit, shift]

theorem centeredCellDigit_injective : Function.Injective centeredCellDigit := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [centeredCellDigit] at h ⊢

/-- Native literal cellSite, with the physical center digit permutation. -/
theorem literal_cellSite_val (x : Lattice N) (d : Fin 4 → Fin 3) (i : Fin 4) :
    (cellSite x d i).val=3*(x i).val+(centeredCellDigit (d i)).val := by
  haveI : NeZero N.val := ⟨N.pos.ne'⟩
  have hx := (x i).val_lt
  have hd := (centeredCellDigit (d i)).isLt
  have hlt : 3*(x i).val+(centeredCellDigit (d i)).val < (N*3 : ℕ+).val := by
    change _ < N.val*3
    omega
  have e : (3*(x i).val+1+shift (d i):ℤ)=
      ((3*(x i).val+(centeredCellDigit (d i)).val:ℕ):ℤ) := by
    push_cast
    rw [centeredCellDigit_shift]
    ring
  unfold cellSite
  rw [e,Int.cast_natCast,ZMod.val_natCast_of_lt hlt]

theorem literal_cellSite_injective :
    Function.Injective (fun p : Lattice N × (Fin 4 → Fin 3) => cellSite p.1 p.2) := by
  haveI : NeZero N.val := ⟨N.pos.ne'⟩
  intro p q e
  rcases p with ⟨x,d⟩
  rcases q with ⟨y,f⟩
  have hv (i : Fin 4) : 3*(x i).val+(centeredCellDigit (d i)).val =
      3*(y i).val+(centeredCellDigit (f i)).val := by
    have h := congrArg (fun z : Lattice (N*3) => (z i).val) e
    simpa only [literal_cellSite_val] using h
  apply Prod.ext
  · funext i
    apply ZMod.val_injective _
    change (x i).val=(y i).val
    have hd := (centeredCellDigit (d i)).isLt
    have hf := (centeredCellDigit (f i)).isLt
    have he := hv i
    omega
  · funext i
    apply centeredCellDigit_injective
    apply Fin.ext
    change (centeredCellDigit (d i)).val=(centeredCellDigit (f i)).val
    have hd := (centeredCellDigit (d i)).isLt
    have hf := (centeredCellDigit (f i)).isLt
    have he := hv i
    omega

theorem literal_cellSite_bijective :
    Function.Bijective (fun p : Lattice N × (Fin 4 → Fin 3) => cellSite p.1 p.2) := by
  haveI : NeZero N.val := ⟨N.pos.ne'⟩
  haveI : NeZero (N*3 : ℕ+).val := ⟨(N*3 : ℕ+).pos.ne'⟩
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨literal_cellSite_injective,?_⟩
  simp only [Lattice,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card]
  change N.val^4*3^4=(N.val*3)^4
  ring

def literalCellEquiv (N : ℕ+) : (Lattice N × (Fin 4 → Fin 3)) ≃ Lattice (N*3) :=
  Equiv.ofBijective _ literal_cellSite_bijective

def literalCellOwner (y : Lattice (N*3)) : Lattice N :=
  ((literalCellEquiv N).symm y).1

def literalCellOffset (y : Lattice (N*3)) : Fin 4 → Fin 3 :=
  ((literalCellEquiv N).symm y).2

theorem literalCellOwner_offset (y : Lattice (N*3)) :
    cellSite (literalCellOwner (N:=N) y) (literalCellOffset (N:=N) y)=y :=
  (literalCellEquiv N).apply_symm_apply y

theorem literalCell_owner_cellSite (x : Lattice N) (d : Fin 4 → Fin 3) :
    literalCellOwner (N:=N) (cellSite x d)=x ∧ literalCellOffset (N:=N) (cellSite x d)=d := by
  have h := (literalCellEquiv N).symm_apply_apply (x,d)
  exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

def literalOwnedCellEquiv (x : Lattice N) :
    (Fin 4 → Fin 3) ≃ {y : Lattice (N*3) // literalCellOwner (N:=N) y=x} where
  toFun d := ⟨cellSite x d,(literalCell_owner_cellSite (N:=N) x d).1⟩
  invFun y := literalCellOffset (N:=N) y.1
  left_inv d := (literalCell_owner_cellSite (N:=N) x d).2
  right_inv y := by
    apply Subtype.ext
    change cellSite x (literalCellOffset (N:=N) y.1)=y.1
    calc
      _ = cellSite (literalCellOwner (N:=N) y.1) (literalCellOffset (N:=N) y.1) :=
        congrArg (fun a => cellSite a (literalCellOffset (N:=N) y.1)) y.property.symm
      _ = _ := literalCellOwner_offset (N:=N) y.1

theorem literalOwnedCell_card (x : Lattice N) :
    (Finset.univ.filter fun y : Lattice (N*3) => literalCellOwner (N:=N) y=x).card=81 := by
  classical
  rw [← Fintype.card_subtype]
  rw [← Fintype.card_congr (literalOwnedCellEquiv x)]
  simp

#print axioms literal_cellSite_val
#print axioms literal_cellSite_bijective
#print axioms literalOwnedCell_card
end
end LiteralCellGeometry
'LiteralCellGeometry.literal_cellSite_val' depends on axioms: [propext, Classical.choice, Quot.sound]
'LiteralCellGeometry.literal_cellSite_bijective' depends on axioms: [propext, Classical.choice, Quot.sound]
'LiteralCellGeometry.literalOwnedCell_card' depends on axioms: [propext, Classical.choice, Quot.sound]
