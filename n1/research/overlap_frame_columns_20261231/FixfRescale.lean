import FixfCharge

/-!
# Repair only vanishing normalization factors without changing the frame maps
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory GoT.WardLib.UnitaryMean LatticeGap LatticeDag LatticeDag.RingSplit Module
namespace FrameRotation

variable {T : Theory} {M : LatticeDag.RingSplit.Free} {N : ℕ} {F : Frame M T}

def safe (F : Frame M T) : Frame M T :=
  { F with c := fun i => if F.c i = 0 then 1 else F.c i }

theorem safe_nonzero (F : Frame M T) (i : ℕ) : (safe F).c i ≠ 0 := by
  by_cases a : F.c i = 0 <;> simp [safe,a]

theorem safe_columns (f : FreeFacts M) (h : ChargeColumns F) : ChargeColumns (safe F) := by
  intro α N j
  obtain ⟨v,r,t⟩ := h α N j
  let x := fun i => (F.J N i).symm (basis (M.X N) j)
  let y := fun i => (⟨T.δb α (x i).val,raise_dim f h N α (x i)⟩ : T.dim (N+1))
  refine ⟨fun i => (safe F).c i • y i,fun _ => rfl,t.congr' ?_⟩
  filter_upwards [tail_nonzero f h] with i hi
  have e : v i = (safe F).c i • y i := by
    apply Subtype.ext
    rw [r]
    simp only [safe,if_neg hi,x,y,Submodule.coe_smul_of_tower]
  rw [e]
  rfl

def ChargeLimit (F : Frame M T) : Prop :=
  ∀ α N σ u v, Tendsto σ atTop atTop → F.To N σ u v →
    F.To (N+1) σ (fun i => F.c (σ i) • T.δb α (u i)) (M.δb N α v)

def movingCharge (h : ChargeColumns F) (N : ℕ) (α : Fin 2) (i : ℕ) :
    M.X N →ₗ[ℂ] T.dim (N+1) :=
  (F.c i • chargeEntry F N α i).codRestrict _ (scaled_mem h N α i)

theorem limit_of_charge (h : ChargeColumns F) : ChargeLimit F := by
  intro α N σ w v t a
  obtain ⟨u,r,k⟩ := a
  let D := fun i => movingCharge h N α i
  let B := fun i => (F.J (N+1) i).toLinearMap.comp (D i)
  have z (j) : Tendsto (fun i => B i (basis (M.X N) j)) atTop (𝓝 (M.δb N α (basis (M.X N) j))) := by
    obtain ⟨y,e,b⟩ := h α N j
    have d : y = fun i => D i (basis (M.X N) j) := funext fun i => Subtype.ext (e i)
    rw [d] at b
    exact b
  refine ⟨fun i => D (σ i) (F.J N (σ i) (u i)),fun i => ?_,basis_limit z t k⟩
  change F.c (σ i) • T.δb α ((F.J N (σ i)).symm (F.J N (σ i) (u i))).val = _
  rw [LinearEquiv.symm_apply_apply,r]

theorem charge_of_limit (a : ChargeLimit F) : ChargeColumns F := by
  intro α N j
  exact a α N id _ _ tendsto_id
    ⟨fun i => (F.J N i).symm (basis (M.X N) j),fun _ => rfl,by
      simp only [id_eq,LinearEquiv.apply_symm_apply]
      exact tendsto_const_nhds⟩

#print axioms FrameRotation.safe
#print axioms FrameRotation.safe_nonzero
#print axioms FrameRotation.safe_columns
#print axioms FrameRotation.ChargeLimit
#print axioms FrameRotation.movingCharge
#print axioms FrameRotation.limit_of_charge
#print axioms FrameRotation.charge_of_limit
end FrameRotation
