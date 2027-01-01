import B7ActualOldOriginalAPSeamSurfaceCount432
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Original A/P Wilson matrix seam perturbation on exactly the same raw
physical links is supported on true boundary rows. Its rank is at most
96 n^3, independently of gauge-weight support. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap
open scoped Matrix BigOperators
variable (n:ℕ)[NeZero n]

def boundarySlot (i:Slot n):Prop:=
  ∃ μ:Fin 4,(coord i.1 μ).val=0 ∨ (coord i.1 μ).val+1=n

theorem seamFree_of_nonboundary (i:Slot n)(h:¬boundarySlot n i):SeamFree i.1:=by
  intro μ
  have h0:(coord i.1 μ).val≠0:=fun he=>h ⟨μ,Or.inl he⟩
  have h1:(coord i.1 μ).val+1≠n:=fun he=>h ⟨μ,Or.inr he⟩
  refine ⟨h1,?_⟩
  intro y hy
  have hi:(coord i.1 μ).val<n:=(coord i.1 μ).isLt
  have hn:1<n:=by omega
  have hp:=predecessor_coord_val_nonwrap i.1 y μ hn hy (by omega)
  omega

local instance : Fintype {i:Slot n//boundarySlot n i}:=Fintype.ofFinite _

def boundaryAxis (i:{i:Slot n//boundarySlot n i}):Fin 4:=Classical.choose i.2

def boundaryEncode (i:{i:Slot n//boundarySlot n i}):
    Fin 4×Bool×Transverse n×Fin 4×Fin 3:=
  (boundaryAxis n i, decide ((coord i.1.1 (boundaryAxis n i)).val=0),
    (coordSiteEquiv n (boundaryAxis n i) i.1.1).2,i.1.2.1,i.1.2.2)

theorem boundaryEncode_injective:Function.Injective (boundaryEncode n):=by
  classical
  intro i j h
  have ha:boundaryAxis n i=boundaryAxis n j:=congrArg Prod.fst h
  have hb:decide ((coord i.1.1 (boundaryAxis n i)).val=0)=
    decide ((coord j.1.1 (boundaryAxis n j)).val=0):=congrArg (fun x=>x.2.1) h
  have hc:(coordSiteEquiv n (boundaryAxis n i) i.1.1).2=
    (coordSiteEquiv n (boundaryAxis n j) j.1.1).2:=congrArg (fun x=>x.2.2.1) h
  have hd:i.1.2.1=j.1.2.1:=congrArg (fun x=>x.2.2.2.1) h
  have he:i.1.2.2=j.1.2.2:=congrArg (fun x=>x.2.2.2.2) h
  have hi: (coord i.1.1 (boundaryAxis n i)).val=0 ∨
      (coord i.1.1 (boundaryAxis n i)).val+1=n:=Classical.choose_spec i.2
  have hj: (coord j.1.1 (boundaryAxis n j)).val=0 ∨
      (coord j.1.1 (boundaryAxis n j)).val+1=n:=Classical.choose_spec j.2
  have hs:i.1.1=j.1.1:=by
    apply (coordSiteEquiv n (boundaryAxis n i)).injective
    apply Prod.ext
    · rw [coordSiteEquiv_first,coordSiteEquiv_first,ha]
      apply Fin.ext
      rw [ha] at hi hb
      by_cases hp:(coord i.1.1 (boundaryAxis n j)).val=0
      · rw [hp]
        have hq:coord j.1.1 (boundaryAxis n j)=0:=by simpa [hp] using hb.symm
        simp [hq]
      · have hq:(coord j.1.1 (boundaryAxis n j)).val≠0:=by
          intro hzero
          simp [hp,hzero] at hb
        omega
    · simpa [ha] using hc
  exact Subtype.ext (Prod.ext hs (Prod.ext hd he))

theorem boundary_card_le:Fintype.card {i:Slot n//boundarySlot n i}≤96*n^3:=by
  have h:=Fintype.card_le_of_injective _ (boundaryEncode_injective n)
  simp [Fintype.card_prod,Transverse,pow_succ,pow_two,mul_assoc] at h
  exact h.trans (by ring_nf; rfl)

def boundaryMask:Op n:=by
  classical
  exact Matrix.diagonal (fun i=>if boundarySlot n i then 1 else 0)

theorem actual_AP_Wilson_difference_boundary (U:Config n):
    wilsonH U-Magnetic.wilsonH U=boundaryMask n*(wilsonH U-Magnetic.wilsonH U):=by
  classical
  ext i j
  simp only [boundaryMask,Matrix.diagonal_mul,Matrix.sub_apply]
  by_cases h:boundarySlot n i
  · simp [h]
  · rw [if_neg h,actual_AP_wilsonH_interior U i j (seamFree_of_nonboundary n i h)]
    simp

theorem actual_AP_Wilson_rank_le (U:Config n):(wilsonH U-Magnetic.wilsonH U).rank≤96*n^3:=by
  classical
  rw [actual_AP_Wilson_difference_boundary n U]
  refine (Matrix.rank_mul_le_left _ _).trans ?_
  rw [boundaryMask,Matrix.rank_diagonal]
  have h:=boundary_card_le n
  simpa [Fintype.card_subtype,Finset.filter_congr,ite_eq_left_iff] using h

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_AP_Wilson_rank_le
