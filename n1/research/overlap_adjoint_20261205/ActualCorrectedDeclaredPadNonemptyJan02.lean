import ActualCorrectedPaddedStencilJan02
import OriginalActualRepairCompatiblePair851

/-! The concrete original declared-pad nonemptiness supplier:
the positive link at the actual fine center of any incident
coarse seed site has ALL actual MID endpoint/plaquette
anchors projecting to that same site. This is valid across
the native periodic seam and for every b≥0 at odd L≥3.
No arbitrary pad witness or region-to-owner surjectivity. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.Reindex Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualReplicaPlaquette851 XuGap.ActualRepairCompatiblePair851
open Paper

/-- Native centered quotient in a single coordinate, after
one genuine signed nearest-neighbor step. The negative
wrapped case is exactly coarse residue zero. -/
private theorem actualCenteredPadScalarJan02
    (L m a:ℕ)(hL:3≤L)(hm:0<m)(ha:a<m)
    [NeZero (L*m)][NeZero m]:
    ∀z:ZMod (L*m), z=(L*a:ℕ) ∨ z=(L*a:ℕ)+1 ∨ z=(L*a:ℕ)-1 →
      (((z.val+(L-1)/2)/L:ℕ):ZMod m)=(a:ℕ) := by
  have hh1:1≤(L-1)/2:=by omega
  have hh2:(L-1)/2+1<L:=by omega
  have hA:L*a<L*m:=Nat.mul_lt_mul_of_pos_left ha (by omega)
  have hA1:L*a+1<L*m:=by
    have h:=Nat.mul_le_mul_left L (Nat.succ_le_of_lt ha)
    rw [Nat.mul_succ] at h
    omega
  intro z hz
  rcases hz with hz|hz|hz
  · subst z
    rw [ZMod.val_natCast_of_lt hA]
    rw [Nat.mul_add_div (by omega : 0<L),Nat.div_eq_of_lt (by omega : (L-1)/2<L),add_zero]
  · rw [hz,←Nat.cast_one,←Nat.cast_add,ZMod.val_natCast_of_lt hA1]
    rw [Nat.add_assoc,Nat.mul_add_div (by omega : 0<L),Nat.div_eq_of_lt (by omega : 1+(L-1)/2<L),add_zero]
  · by_cases ha0:a=0
    · subst a
      have hp:0<L*m:=Nat.mul_pos (by omega) hm
      have hwrap:((L*m-1:ℕ):ZMod (L*m))=-1:=by
        rw [Nat.cast_sub (by omega : 1≤L*m),ZMod.natCast_self,Nat.cast_one,zero_sub]
      rw [hz,Nat.mul_zero,Nat.cast_zero,zero_sub,←hwrap,ZMod.val_natCast_of_lt (by omega : L*m-1<L*m)]
      have hdiv:(L*m-1+(L-1)/2)/L=m:=by
        apply Nat.div_eq_of_lt_le
        · rw [Nat.mul_comm m L]; omega
        · rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm m L]; omega
      rw [hdiv,ZMod.natCast_self,Nat.cast_zero]
    · have ha1:1≤a:=Nat.one_le_iff_ne_zero.mpr ha0
      have hprod:1≤L*a:=by
        have h:=Nat.mul_le_mul_left L ha1
        simp only [Nat.mul_one] at h
        omega
      rw [hz,←Nat.cast_one,←Nat.cast_sub hprod,
        ZMod.val_natCast_of_lt (by omega : L*a-1<L*m)]
      have hdiv:(L*a-1+(L-1)/2)/L=a:=by
        apply Nat.div_eq_of_lt_le
        · rw [Nat.mul_comm a L]; omega
        · rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm a L]; omega
      rw [hdiv]

variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (L:ℕ)(hL:3≤L)(hn:N.val=L*M.val)(cutN:Paper.Lattice N)
variable (u:NativeSite M.val)

local notation "center"=>fineCenter L (by omega : 0<L) hn (fromNativeSite u)
local notation "p"=>siteEquiv N cutN center

/-- Exact inverse physical-site coordinate after a MID
translation by one (possibly negative) unit step. -/
private theorem actualMIDCenterInverseCoordJan02 (x:Paper.Lattice N)
    (v:Paper.Lattice N)(hx:x=p+v)(j:Fin 4):
    ((coord ((siteEquiv N cutN).symm x) j).val:ZMod N.val)=
      (L*(u j).val:ℕ)+v j:=by
  have h:=congrFun ((siteEquiv N cutN).apply_symm_apply x) j
  rw [site_apply,finEquiv_cast,hx,Pi.add_apply,site_apply,finEquiv_cast] at h
  have h0:(coord center j).val=L*(u j).val:=by
    rw [fineCenterCoord]
    congr 1
    fin_cases j <;> rfl
  rw [h0] at h
  calc
    _=(((coord ((siteEquiv N cutN).symm x) j).val:ZMod N.val)+cutN j+1)-(cutN j+1):=by abel
    _=((L*(u j).val:ℕ):ZMod N.val)+v j:=by rw [h]; abel

/-- The exact centered parent of the actual MID center and
both neighboring inverse physical stored sites. -/
private theorem actualMIDCenterNeighborParentJan02 (x:Paper.Lattice N)
    (h:x=p ∨ (∃i:Fin 4,x=p+unitStep i) ∨ (∃i:Fin 4,x=p-unitStep i)):
    nativeCenteredParent (m:=M.val) L ((siteEquiv N cutN).symm x)=u:=by
  funext j
  let z:ZMod N.val:=((coord ((siteEquiv N cutN).symm x) j).val:ℕ)
  have hzval:z.val=(coord ((siteEquiv N cutN).symm x) j).val:=
    ZMod.val_natCast_of_lt (coord ((siteEquiv N cutN).symm x) j).isLt
  have hz:z=(L*(u j).val:ℕ)∨z=(L*(u j).val:ℕ)+1∨z=(L*(u j).val:ℕ)-1:=by
    rcases h with h|⟨i,h⟩|⟨i,h⟩
    · left
      simpa [z] using actualMIDCenterInverseCoordJan02 L hL hn cutN u x 0 (by simpa using h) j
    · have h0:=actualMIDCenterInverseCoordJan02 L hL hn cutN u x (unitStep i) h j
      by_cases e:j=i
      · exact Or.inr (Or.inl (by simpa [z,unitStep,e] using h0))
      · exact Or.inl (by simpa [z,unitStep,e] using h0)
    · have h0:=actualMIDCenterInverseCoordJan02 L hL hn cutN u x (-unitStep i) (by simpa only [sub_eq_add_neg] using h) j
      by_cases e:j=i
      · exact Or.inr (Or.inr (by simpa [z,unitStep,e,sub_eq_add_neg] using h0))
      · exact Or.inl (by simpa [z,unitStep,e] using h0)
  unfold nativeCenteredParent
  rw [←hzval,←ZMod.natCast_zmod_val (u j)]
  -- Rewrite the native fine period ONLY, preserving the
  -- centered coarse quotient and all actual ZMod residues.
  have hscalar:∀z:ZMod N.val,z=(L*(u j).val:ℕ)∨z=(L*(u j).val:ℕ)+1∨z=(L*(u j).val:ℕ)-1→
      (((z.val+(L-1)/2)/L:ℕ):ZMod M.val)=((u j).val:ℕ):=by
    simpa only [hn] using (actualCenteredPadScalarJan02 L M.val (u j).val hL M.pos (ZMod.val_lt (u j)))
  exact hscalar z hz

/-- Every true MID adjacency anchor of the chosen actual
positive center link is center or one nearest neighbor.
The plaquette branch includes both inverse predecessor
roots and all physical signed periodic edges. -/
theorem actualMIDCenterLinkProjectionSingletonJan02:
    actualMIDOwnerAdjacencyProjection432 (M:=M) L cutN (p,0)⊆{u}:=by
  classical
  intro y hy
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
  have h: x=p ∨ (∃i:Fin 4,x=p+unitStep i) ∨ (∃i:Fin 4,x=p-unitStep i):=by
    obtain ⟨_,hx⟩:=Finset.mem_filter.mp hx
    rcases hx with h|⟨i,j,h⟩
    · simpa only [actualMidLinkEndSites432,Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨0,h⟩)
    · simp only [actualMidPlaquetteStoredLinks432,Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with h|h|h|h
      · exact Or.inl (congrArg Prod.fst h).symm
      · exact Or.inr (Or.inr ⟨i,by
          have he:=congrArg Prod.fst h
          change p=x+unitStep i at he
          rw [he]; abel⟩)
      · exact Or.inl (congrArg Prod.fst h).symm
      · exact Or.inr (Or.inr ⟨j,by
          have he:=congrArg Prod.fst h
          change p=x+unitStep j at he
          rw [he]; abel⟩)
  exact Finset.mem_singleton.mpr (actualMIDCenterNeighborParentJan02 L hL hn cutN u x h)

/-- All actual stored links have a true projected anchor:
their own initial site is included in the original MID
endpoint set. Independent of any numeric change test. -/
theorem actualMIDOwnerAdjacencyProjectionNonemptyJan02
    (e:ActualMidStoredLink432 N):
    (actualMIDOwnerAdjacencyProjection432 (M:=M) L cutN e).Nonempty:=by
  classical
  refine ⟨nativeCenteredParent (m:=M.val) L ((siteEquiv N cutN).symm e.1),?_⟩
  apply Finset.mem_image.mpr
  refine ⟨e.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl ?_⟩,rfl⟩
  simp [actualMidLinkEndSites432]

variable {F B C K Flag:Type}[Fintype F][Fintype B][Fintype C][Fintype K][Fintype Flag]
 [DecidableEq F][DecidableEq B][DecidableEq C][DecidableEq K][DecidableEq Flag]
variable (X:Input (n:=N.val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=K))
variable (b:ℕ)(flag:Flag→NativeSite M.val)(Sf:Finset F)(Sn:Finset B)(Bad:Finset Flag)

/-- Actual nonempty declared pad for EVERY genuine selected
seed, from its original nonempty incident set. This closes
the primitive geometric input of the actual owner-region
surjectivity and picked-word completeness proofs. -/
theorem actualCorrectedSelectedPadNonemptyJan02(s:actualChosenSeeds Sf Sn Bad):
    (actualCorrectedSelectedPadJan02 X L cutN b flag Sf Sn Bad s).Nonempty:=by
  classical
  let u:=generatedSeedAnchor X L flag Sf Sn Bad s
  have hu:u∈actualCorrectedPossibleSeedSitesJan02 X L flag s.val:=
    actualGeneratedSeedAnchorMem X L flag Sf Sn Bad s
  let center:=fineCenter L (by omega : 0<L) hn (fromNativeSite u)
  let e:ActualMidStoredLink432 N:=(siteEquiv N cutN center,0)
  refine ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
  intro x hx
  have he:=actualMIDCenterLinkProjectionSingletonJan02 L hL hn cutN u hx
  have hxu:x=u:=Finset.mem_singleton.mp he
  exact ⟨u,hu,by rw [hxu,dist_self]; positivity⟩

end Step17Source.Occupied.Marked
end
