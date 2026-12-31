import TraceSpin.Lift
import LatticeDag.Charges

/-! A dotted doublet at doubled dimension seven is a dotted variation of a scalar. A zero antisymmetric second variation detects the zero doublet. -/

noncomputable section

open Filter Topology Set Function
open Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel
open Recon.Free Recon.Free.Tab
open GoT GoT.Theory LatticeGap
open LatticeDag.Charges
namespace TraceSpin

variable {T : Theory} {F : Frame freeM T}

def Dotted (T : Theory) (Y : Fin 2 → T.L) : Prop :=
  ∀ (A B : SL2) i, T.rot (A,B) (Y i) = ∑ j, (B⁻¹).1 i j • Y j

theorem highest {Y : Fin 2 → T.L} (d : Dotted T Y) :
    (∀ A, T.rot (A,1) (Y 1) = Y 1) ∧
      (∀ u, T.rot (1,Sl2.dg u) (Y 1) = (u:ℂ) • Y 1) ∧
      T.rot (1,Sl2.up 1) (Y 1) = Y 1 ∧ T.rot (1,Sl2.wl) (Y 1) = -Y 0 := by
  have w : ((Sl2.wl)⁻¹).1 = !![0,1;-1,0] := by
    rw [Matrix.SpecialLinearGroup.coe_inv]; simp [Sl2.wl,Matrix.adjugate_fin_two]
  simp only [d (B := 1),d (A := 1),LatticeDag.Ring.inv_up,LatticeDag.Ring.inv_dg,w,Fin.sum_univ_two]
  simp

theorem at_frame (e : T.dim 7 ≃ₗ[ℂ] freeM.X 7)
    (he : ∀ g (v w : T.dim 7), (w : T.L) = T.rot g v → e w = freeM.rot 7 g (e v))
    {Y : Fin 2 → T.L} (d : Dotted T Y) (m : Y 1 ∈ T.dim 7) :
    ∃ c : ℂ, inc 7 (e ⟨Y 1,m⟩) = c • (V-W) := by
  let x : E 7 := e ⟨Y 1,m⟩
  have push {g : SL2 × SL2} {c : ℂ} (h : T.rot g (Y 1) = c • Y 1) :
      rotA g (inc 7 x) = c • inc 7 x := by
    have a := he g ⟨_,m⟩ (c • ⟨_,m⟩) h.symm
    rw [map_smul] at a
    rw [← inc_rot grade colour',←map_smul]
    exact congrArg (inc 7) a.symm
  obtain ⟨l,r,h,-⟩ := highest d
  refine unique (inc_low x) (fun z => push ?_) (fun z => push ?_) ?_ ?_
  · simpa using r z
  · simpa using l (Sl2.dg z)
  · simpa using push (c := 1) ((l Sl2.wl).trans (one_smul ℂ _).symm)
  · simpa using push (c := 1) (h.trans (one_smul ℂ _).symm)

theorem exact_dot (fr : F.Free3) (ro : LabelRotations T) (s : ChargeSpinT T)
    {Y : Fin 2 → T.L} (d : Dotted T Y) (m : Y 1 ∈ T.dim 7) :
    ∃ v ∈ T.dim 6, (∀ g, T.rot g v = v) ∧ (∀ i, Y i = T.δb i v) ∧
      (T.δb 0 (Y 1) = 0 → ∀ i, Y i = 0) := by
  obtain ⟨x,hx,fx,mx,nx⟩ := primitive fr ro
  let X (i) := T.δb i x
  have d' : Dotted T X := by
    intro A B i
    simp only [X,s.spinb,fx]
  obtain ⟨e,he⟩ := fr.same 7
  obtain ⟨a,ha⟩ := at_frame e he d m
  obtain ⟨b,hb⟩ := at_frame e he d' mx
  have bn : b ≠ 0 := by
    intro k
    rw [k,zero_smul,← map_zero (inc 7), ←map_zero e] at hb
    have z : T.δb 1 x = 0 := congrArg Subtype.val (e.injective (inc_inj hb))
    exact nx (by rw [z,map_zero])
  let t := a/b
  have eq : Y 1 = t • X 1 := by
    have v : e ⟨Y 1,m⟩ = e (t • ⟨X 1,mx⟩) := by
      apply inc_inj (N := 7)
      rw [map_smul,map_smul,ha,hb,smul_smul,div_mul_cancel₀ _ bn]
    exact congrArg Subtype.val (e.injective v)
  have all (i) : Y i = t • X i := by
    fin_cases i
    · have h := congrArg (T.rot (1,Sl2.wl)) eq
      rw [map_smul,(highest d).2.2.2,(highest d').2.2.2,smul_neg] at h
      exact neg_injective h
    · exact eq
  refine ⟨t • x, Submodule.smul_mem _ _ hx, fun g => by rw [map_smul,fx],
    fun i => by rw [map_smul]; exact all i, fun p i => ?_⟩
  rw [eq,map_smul] at p
  rw [all,(smul_eq_zero.mp p).resolve_right nx,zero_smul]

end TraceSpin

#print axioms TraceSpin.highest
#print axioms TraceSpin.at_frame
#print axioms TraceSpin.exact_dot
