/- Source-specific port for the original 4.19 LatticeDag tree; not replayed
against that tree in the pinned 4.32 environment. The actual analytic
#1884/#1910 source input is mathematical, not a Lean proof. -/
import LatticeDag.Split.Ring.Neutral
import LatticeDag.Symmetry

noncomputable section
open scoped BigOperators
open LatticeGap LatticeDag.Symmetry
namespace LatticeDag.OriginalChargeAdapter

def spinPhase (a : Fin 4) : ℂ := if a.val < 2 then Complex.I else -Complex.I
def letterPhase : Letter → ℂ
  | .curv _ _ _ => 1
  | .gluino _ a => spinPhase a
def factorPhase (p : Factor) := letterPhase p.1

def rawQuarter : Raw →ₐ[ℂ] Raw :=
  FreeAlgebra.lift ℂ fun p => factorPhase p • FreeAlgebra.ι ℂ p

theorem rawQuarter_gen (p : Factor) :
    rawQuarter (FreeAlgebra.ι ℂ p) = factorPhase p • FreeAlgebra.ι ℂ p := by
  simp [rawQuarter]

theorem factorPhase_four (p : Factor) : factorPhase p ^ 4 = 1 := by
  obtain ⟨_ | ⟨ds,a⟩, b⟩ := p
  · simp [factorPhase,letterPhase]
  · unfold factorPhase letterPhase spinPhase
    split_ifs <;> rw [show (4:ℕ)=2*2 by decide,pow_mul] <;>
      simp [Complex.I_sq]

theorem rawQuarter_word (l : List Factor) :
    rawQuarter (word l) = (l.map factorPhase).prod • word l := by
  induction l with
  | nil => simp [word]
  | cons a l ih =>
    simp only [word,List.map_cons,List.prod_cons,map_mul,rawQuarter_gen]
    rw [show rawQuarter ((l.map (FreeAlgebra.ι ℂ)).prod) =
      (l.map factorPhase).prod • ((l.map (FreeAlgebra.ι ℂ)).prod) from ih]
    rw [smul_mul_assoc,mul_smul_comm,smul_smul]

theorem rawQuarter_four (P : Raw) :
    rawQuarter (rawQuarter (rawQuarter (rawQuarter P))) = P := by
  induction P using FreeAlgebra.induction with
  | grade0 r => simp only [AlgHom.commutes]
  | grade1 p =>
    simp only [rawQuarter_gen,map_smul,smul_smul]
    rw [show factorPhase p * factorPhase p * factorPhase p * factorPhase p =
      factorPhase p ^ 4 by ring,factorPhase_four,one_smul]
  | add P Q h h' => simp only [map_add,h,h']
  | mul P Q h h' => simp only [map_mul,h,h']

theorem turn_quarter (u : XuGap.ActualFiniteSU2OverlapU01.SU2) (P : Raw) :
    turn u (rawQuarter P) = rawQuarter (turn u P) := by
  induction P using FreeAlgebra.induction with
  | grade0 r => simp only [AlgHom.commutes]
  | grade1 p =>
    simp only [rawQuarter_gen,map_smul,turn_ι,map_sum,Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    change factorPhase p • (_ • FreeAlgebra.ι ℂ (p.1,b)) =
      _ • (factorPhase (p.1,b) • FreeAlgebra.ι ℂ (p.1,b))
    rw [show factorPhase (p.1,b) = factorPhase p from rfl,smul_comm]
  | mul P Q h h' => simp only [map_mul,h,h']
  | add P Q h h' => simp only [map_add,h,h']

theorem rawQuarter_rawDim {n : ℕ} {P : Raw} (h : P ∈ rawDim n) :
    rawQuarter P ∈ rawDim n := by
  induction h using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul c x _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h
  | mem x hx =>
    obtain ⟨l,h0,hw,rfl⟩ := hx
    rw [rawQuarter_word]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l,h0,hw,rfl⟩)

theorem rawQuarter_dim {n : ℕ} {P : Raw} (h : P ∈ polyDim n) :
    rawQuarter P ∈ polyDim n :=
  ⟨rawQuarter_rawDim h.1,fun u => by rw [turn_quarter,h.2 u]⟩

/-- Actual old Smooth fields, not solutions of the free equations. -/
def phaseSmooth (Φ : Smooth) : Smooth where
  A := Φ.A
  A_smooth := Φ.A_smooth
  size := Φ.size
  ψ k α x := spinPhase α • Φ.ψ k α x
  ψ_smooth k α := (Φ.ψ_smooth k α).const_smul _

theorem eval_quarter (Φ : Smooth) (P : Raw) :
    Φ.value (rawQuarter P) = (phaseSmooth Φ).value P := by
  induction P using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes,AlgHom.commutes,AlgHom.commutes]
  | grade1 p =>
    rw [rawQuarter_gen,map_smul]
    refine Eq.trans ?_ (FreeAlgebra.lift_ι_apply _ _).symm
    rw [show Φ.value (FreeAlgebra.ι ℂ p) = Φ.factor p from FreeAlgebra.lift_ι_apply _ _]
    obtain ⟨⟨ds,ρ,σ⟩ | ⟨ds,α⟩,a⟩ := p
    · exact one_smul _ _
    · change spinPhase α • ExteriorAlgebra.ι ℂ
        (fun k => Φ.covs ds (Φ.ψ k α) 0 a) =
        ExteriorAlgebra.ι ℂ fun k => Φ.covs ds
          (fun x => spinPhase α • Φ.ψ k α x) 0 a
      rw [← map_smul]
      congr 1
      funext k
      rw [covs_smul Φ _ (Φ.ψ_smooth k α)]; rfl
  | mul P Q h h' => rw [map_mul,map_mul,h,h',map_mul]
  | add P Q h h' => rw [map_add,map_add,h,h',map_add]

theorem rawQuarter_zero {P : Raw} (h : P ∈ classicalZero) :
    rawQuarter P ∈ classicalZero :=
  mem_zero.2 fun Φ => by rw [eval_quarter,mem_zero.1 h]

def cQuarter : Classical →ₗ[ℂ] Classical :=
  classicalZero.mapQ classicalZero rawQuarter.toLinearMap
    (fun _ h => rawQuarter_zero h)

theorem cQuarter_mk (P : Raw) :
    cQuarter (classicalZero.mkQ P) = classicalZero.mkQ (rawQuarter P) := rfl

theorem cQuarter_upTo {n : ℕ} {x : Classical} (h : x ∈ labelsUpTo n) :
    cQuarter x ∈ labelsUpTo n := by
  obtain ⟨P,hP,rfl⟩ := h
  exact ⟨rawQuarter P,rawQuarter_dim hP,rfl⟩

theorem cQuarter_labels {x : Classical} (h : x ∈ labels) : cQuarter x ∈ labels :=
  iSup_le (fun n _ hx => Submodule.mem_iSup_of_mem n (cQuarter_upTo hx)) h

def lQuarter : Label →ₗ[ℂ] Label :=
  (cQuarter.comp labels.subtype).codRestrict labels fun V => cQuarter_labels V.2

theorem lQuarter_mk (V : Label) (P : Raw) (h : V.1 = classicalZero.mkQ P) :
    (lQuarter V).1 = classicalZero.mkQ (rawQuarter P) := by
  change cQuarter V.1 = _
  rw [h,cQuarter_mk]

theorem lQuarter_four (V : Label) :
    lQuarter (lQuarter (lQuarter (lQuarter V))) = V := by
  obtain ⟨P,h⟩ := exists_raw V
  exact Subtype.ext (by rw [lQuarter_mk _ _ (lQuarter_mk _ _ (lQuarter_mk _ _
    (lQuarter_mk V P h))),rawQuarter_four,h])

theorem lQuarter_dim (n : ℕ) (V : Label) (h : V ∈ Label.dim n) :
    lQuarter V ∈ Label.dim n := cQuarter_upTo h

end LatticeDag.OriginalChargeAdapter
