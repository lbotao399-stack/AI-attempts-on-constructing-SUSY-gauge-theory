import B7ActualOldOriginalPartitionSizeCommonScalarEntire432

/-! Construct actual original Energy.Disk using bare entire A/P and one
true compensated scalar, preserving the prescribed CouplingFamily.
The actual finite real denominator matches are explicit data receipts.
No new scalar choice or physical pressure estimate. Source only. -/
noncomputable section
open Set LatticeGap LatticeDag LatticeDag.Energy
namespace B7ActualOldBarePartition
variable (fam:CouplingFamily)

def actualDiskFromEntire
    (R:ℝ)(hR:0<R)(hlo:0≤fam.lo)(hhi:fam.hi≤R/8)
    (w:ℝ→ℕ→ℕ→ℝ)(W A P b:ℕ→ℕ→ℂ→ℂ)
    (hW:∀i N δ,δ∈fam.I→W i N δ=(w δ i N:ℂ))
    (hA:∀i N δ,δ∈fam.I→A i N (b i N δ)=(ZA fam δ i N:ℂ))
    (hP:∀i N δ,δ∈fam.I→P i N (b i N δ)=(ZP fam δ i N:ℂ))
    (hb:∀i N δ,δ∈fam.I→b i N δ=((fam.tr δ).β i N:ℂ)):
    Disk fam where
  R:=R
  pos:=hR
  lo:=hlo
  hi:=hhi
  w:=w
  F i N z:=Complex.exp (-W i N z)*A i N (b i N z)
  FP i N z:=Complex.exp (-W i N z)*P i N (b i N z)
  b:=b
  F_eq:=by
    intro i N δ hδ
    rw [hW i N δ hδ,hA i N δ hδ]
    push_cast
    rw [Complex.ofReal_exp]
  FP_eq:=by
    intro i N δ hδ
    rw [hW i N δ hδ,hP i N δ hδ]
    push_cast
    rw [Complex.ofReal_exp]
  b_eq:=hb

end B7ActualOldBarePartition
