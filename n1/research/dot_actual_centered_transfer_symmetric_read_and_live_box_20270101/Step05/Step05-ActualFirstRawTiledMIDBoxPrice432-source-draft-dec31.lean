import Step05ActualFirstRawTiledMIDBox432
import ActualOldRegisteredBoxColumnPrice432

/-! Fixed before-L row/column price of the literal four-tiled
original MID Box. Hard factor four occurs only in the raw row;
a fixed raw tile can have at most one actual MID source. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualAffectedCoarseBoxPrice851
open scoped BigOperators Matrix
variable (N M:ℕ+)(cutF:Paper.Lattice(N*2))(cutN:Paper.Lattice N)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local notation "MF" => RegisteredFace N.val
local notation "RF" => RegisteredFace(N*2).val
local notation "C" => RegisteredFace M.val

theorem actualFirstRawTiledBoxSourceMem432(L K:ℕ)(q:C)(f:RF)(p:MF)(ab:Fin 2×Fin 2)
    (htile:actualFirstRawMIDTile432 N cutF cutN p ab=f)
    (hf:f∈actualFirstRegisteredRawTiledBox432 N M cutF cutN L K q):
    p∈actualOldRegisteredFineBox432 L K q:=by
  obtain ⟨z,hz,he⟩:=Finset.mem_image.mp hf
  have hp:=actualFirstRawMIDTileSameBase432 N cutF cutN p z.1 ab z.2 (htile.trans he.symm)
  simpa [hp] using (Finset.mem_product.mp hz).1

theorem actualFirstRawTiledBoxRow432(L K:ℕ)(hL:0<L)(hNM:N.val=L*M.val)(k:ℝ)(hk:0≤k)(z:C×Fin 3):
    ∑p:RF,|fineBoxCoef (actualFirstRegisteredRawTiledBox432 N M cutF cutN L K) k p z|≤
      k*(24*(L:ℝ)^4*(2*(K:ℝ)+1)^4):=by
  classical
  have hc:=actualFirstRegisteredRawTiledBoxCard432 N M cutF cutN L K hL hNM z.1
  have hh:((actualFirstRegisteredRawTiledBox432 N M cutF cutN L K z.1).card:ℝ)≤
      24*(L:ℝ)^4*(2*(K:ℝ)+1)^4:=by exact_mod_cast hc
  unfold fineBoxCoef
  simp only [apply_ite abs,abs_of_nonneg hk,abs_zero,←Finset.sum_filter]
  rw [show Finset.univ.filter (fun p:RF=>p∈actualFirstRegisteredRawTiledBox432 N M cutF cutN L K z.1)=
    actualFirstRegisteredRawTiledBox432 N M cutF cutN L K z.1 by ext p;simp]
  simpa [Finset.sum_const,nsmul_eq_mul,mul_comm] using mul_le_mul_of_nonneg_left hh hk

theorem actualFirstRawTiledBoxColumn432
    (Xmid:Input (n:=N.val)(m:=M.val)(F:=MF)(B:=RegisteredBond M.val)(C:=C)(K:=RegisteredComplement M.val))
    (hFine:∀p,Xmid.fx p=p.1)
    (hCoarse:∀q,Xmid.cx q=q.1∧Xmid.cμ q=orderedFaceAxis q.2 0∧Xmid.cν q=orderedFaceAxis q.2 1)
    (L K:ℕ)(k:ℝ)(hk:0≤k)(f:RF):
    ∑z:C×Fin 3,|fineBoxCoef (actualFirstRegisteredRawTiledBox432 N M cutF cutN L K) k f z|≤
      3*k*(256*(1+(K:ℝ))^4):=by
  classical
  by_cases hx:∃p:MF,∃ab:Fin 2×Fin 2,actualFirstRawMIDTile432 N cutF cutN p ab=f
  · obtain ⟨p,ab,htile⟩:=hx
    apply le_trans (Finset.sum_le_sum (fun z _=>?_))
      (actualOldRegisteredBoxFineColumn432 Xmid hFine hCoarse L K k hk p)
    unfold fineBoxCoef
    by_cases hf:f∈actualFirstRegisteredRawTiledBox432 N M cutF cutN L K z.1
    · have hp:=actualFirstRawTiledBoxSourceMem432 N M cutF cutN L K z.1 f p ab htile hf
      simp [hf,hp]
    · simp [hf]
  · have hn(q:C):f∉actualFirstRegisteredRawTiledBox432 N M cutF cutN L K q:=by
      intro hf
      obtain ⟨z,_,he⟩:=Finset.mem_image.mp hf
      exact hx ⟨z.1,z.2,he⟩
    simp [fineBoxCoef,hn]
    positivity

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstRawTiledBoxColumn432
