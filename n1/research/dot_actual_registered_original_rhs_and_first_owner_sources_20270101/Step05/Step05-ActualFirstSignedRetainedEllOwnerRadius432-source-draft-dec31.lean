import Step05ActualFirstSignedPhysicalParentRadius432
import Step05ActualFirstSignedStrongSeedIncident432

/-! Literal §10.2 one-factor retained ell_R endpoint bound.
The label roster includes the original lifted displacement, root
paths and orientation shifts (before periodized sum). This does
not infer a read from an arbitrary numerical ell matrix. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeSignedRootedPredictor851
noncomputable section
open scoped BigOperators
variable (N M:ℕ+)(L:ℕ)(cutF:Paper.Lattice(N*2))(cutN:Paper.Lattice N)
(hNM:N.val=L*M.val)(h:ActualFirstSignedChannel432)
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "RF" => RegisteredFace(N*2).val
local notation "Ph" => fun x=>compoundNativeParent N M L cutN
  (actualFirstSignedFineSiteAt432 N h (cutN+1) (siteEquiv (N*2) cutF x))

/-- Reentry of one actual retained lifted ell factor. The endpoint
identifies the oriented face base after the original two endpoint
allowances, not merely a canonical representative of its torus
residue. Original R=floor(r/100000) in physical fine units. -/
theorem actualFirstSignedRetainedEllOwnerRadius432
    (ell:Matrix (RF×Fin 3) (RF×Fin 3) ℝ)
    (Label:RF→RF→Type)[∀p q,Fintype (Label p q)]
    (route:∀p q,Label p q→List Step)
    (c:∀p q,Label p q→Fin 3→Fin 3→ℝ)
    (r:ℝ)(R:ℕ)
    (hR:(R:ℝ)≤r/100000)
    (hr:1000≤r)
    (hEnd:∀p q l,endSigned p.1 (route p q l)=q.1)
    (hLength:∀p q l,(route p q l).length≤2*R+4)
    (hEll:∀p a q b,ell (p,a) (q,b)=∑ l:Label p q,c p q l a b)
    (p:RF)(a:Fin 3)(q:RF)(b:Fin 3)
    (hne:ell (p,a) (q,b)≠0):
    dist (Ph p.1) (Ph q.1)≤r/50:=by
  classical
  obtain ⟨l,hl⟩:∃l:Label p q,c p q l a b≠0:=by
    by_contra hn
    push_neg at hn
    apply hne
    rw [hEll]
    exact Finset.sum_eq_zero (fun l _=>hn l)
  have hd:=actualFirstSignedPhysicalParentPathRadius432 L cutF cutN hNM h p.1 (route p q l)
  rw [hEnd] at hd
  have hh:((route p q l).length:ℝ)≤2*(R:ℝ)+4:=by
    exact_mod_cast hLength p q l
  linarith

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstSignedRetainedEllOwnerRadius432
