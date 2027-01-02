import ActualIntrinsicHeaderCopyPrefixJan02
import ActualIntrinsicStaticRegionalPostDecodeJan02

/-! Physical-code prefix after actual regional scalar rank decode.
An absent regional owner gives no native source and has multiplicity
zero; a present one uses the precise original native exponent and its
numbered copy prefix. This is the common-stage code needed for direct
multi-component assembly, not the local Fin region rank. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Step17Source.Occupied.IntrinsicRegionalScalarKeyJan02
open OriginalActualCompletePathMatrix948
noncomputable section
variable {G Seed E K Ticket Basis Mark:Type}
 [Fintype G][DecidableEq G][Fintype Seed][DecidableEq Seed]
 [Fintype E][DecidableEq E][DecidableEq K][DecidableEq Ticket]
variable (D B R S:PathMatrix G G)
local notation "SI"=>intrinsicScalarShape (Seed:=Seed) B R
local notation "ES"=>ActualStageExponentKey D SI E
local notation "EA"=>ActualStageExponentKey D S E
local notation "KS"=>Finset Seed⊕(K⊕(Option Ticket⊕(ES×ℕ)))
local notation "KA"=>Finset Seed⊕(K⊕(Option Ticket⊕(EA×ℕ)))
variable {q:ℕ}(P:Fin q→PathMatrix G G)(owner:Fin q↪OwnerKey Seed)
variable (iso:∀u i j,(P u).Path i j≃R.Path i j)
variable (split:∀i j,S.Path i j≃B.Path i j⊕(Σu:Fin q,(P u).Path i j))
local notation "dec"=>actualIntrinsicStaticKeyDecodeJan02 D B R S P owner iso split
local notation "enc"=>actualIntrinsicStaticKeyEncodeJan02 D B R S P owner iso split
local notation "eDec"=>actualIntrinsicStageExponentDecodeJan02 D B R S P owner iso split

def actualIntrinsicStaticPhysicalMultiplicityJan02(mult:EA→ℕ)(e:ES):ℕ:=
  (eDec e).elim 0 mult

/-- Exact physical key set from the successful all-or-nothing decoder.
No rejected malformed static key was dropped by filterMap. -/
theorem actualIntrinsicStaticPrefixTransportJan02
    (static:Finset KS)(native:Finset KA)(mult:EA→ℕ)
    (hExact:∀k:KS,k∈static↔∃u∈native,dec k=some u)
    (hPrefix:∀e i,(.inr (.inr (.inr (e,i))):KA)∈native↔i<mult e)
    (e:ES)(i:ℕ):
    (.inr (.inr (.inr (e,i))):KS)∈static↔
      i<actualIntrinsicStaticPhysicalMultiplicityJan02 D B R S P owner iso split mult e:=by
  rw [hExact]
  unfold actualIntrinsicStaticPhysicalMultiplicityJan02
  cases he:eDec e with
  | none=>simp [actualIntrinsicStaticKeyDecodeJan02,he]
  | some u=>
    simp only [actualIntrinsicStaticKeyDecodeJan02,he,Option.map_some,Option.elim_some,
      Option.some.injEq]
    constructor
    · rintro ⟨k,hk,rfl⟩
      exact (hPrefix u i).mp hk
    · intro hi
      exact ⟨_,(hPrefix u i).mpr hi,rfl⟩

/-- Ordered source parser exact outer key membership. Inner first
basis/mark records remain unchanged except the same actual key decode;
the mergeSort is a permutation at the fixed reference-derived rank. -/
theorem actualIntrinsicStaticEntryKeyJan02
    (r:KS×List (Option (KS×Basis×Finset Mark)))
    (v:KA×List (Option (KA×Basis×Finset Mark)))
    (h:actualIntrinsicStaticFirstEntryDecodeJan02 D B R S P owner iso split r=some v):
    dec r.1=some v.1:=by
  rcases r with ⟨k,ls⟩
  unfold actualIntrinsicStaticFirstEntryDecodeJan02 at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨u,hu,rs,hr,hv⟩:=h
  exact (Prod.mk.inj (Option.some.inj hv)).1 ▸ hu

theorem actualIntrinsicStaticRowsMapKeysJan02
    (rows:List (KS×List (Option (KS×Basis×Finset Mark))))
    (decoded:List (KA×List (Option (KA×Basis×Finset Mark))))
    (h:rows.mapM (actualIntrinsicStaticFirstEntryDecodeJan02 D B R S P owner iso split)=some decoded):
    (rows.map Prod.fst).mapM dec=some (decoded.map Prod.fst):=by
  induction rows generalizing decoded with
  | nil=>simp at h;subst decoded;rfl
  | cons r rs ih=>
    simp only [List.mapM_cons,Option.bind_eq_some_iff] at h
    obtain ⟨v,hv,vs,hvs,hout⟩:=h
    have hd:=actualIntrinsicStaticEntryKeyJan02 D B R S P owner iso split r v hv
    have ht:=ih vs hvs
    subst decoded
    simp [List.mapM_cons,hd,ht]

theorem actualIntrinsicStaticRowsDecodedMembershipJan02
    (static:List KS)(native:List KA)(h:static.mapM dec=some native)(k:KS):
    k∈static↔∃u∈native,dec k=some u:=by
  induction static generalizing native with
  | nil=>simp at h; subst native; simp
  | cons r rs ih=>
    simp only [List.mapM_cons,Option.bind_eq_some_iff] at h
    obtain ⟨u,hu,us,hus,he⟩:=h
    subst native
    constructor
    · intro hk
      rcases List.mem_cons.mp hk with hk|hk
      · exact ⟨u,by simp,by simpa [hk] using hu⟩
      · obtain ⟨v,hv,hd⟩:=(ih us hus).mp hk
        exact ⟨v,by simp [hv],hd⟩
    · rintro ⟨v,hv,hk⟩
      rcases List.mem_cons.mp hv with hv|hv
      · subst v
        have he:=actualIntrinsicStaticKeyDecodedInjJan02 D B R S P owner iso split k r u hk hu
        exact List.mem_cons.mpr (Or.inl he)
      · exact List.mem_cons.mpr (Or.inr ((ih us hus).mpr ⟨v,hv,hk⟩))

end
end Step17Source.Occupied.Marked
