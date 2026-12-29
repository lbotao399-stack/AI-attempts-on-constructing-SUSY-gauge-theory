import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Actual Regions (2) countable attached kernel labels:
finite signed slots, each with the original countable complete
path/mark label. Absolute product roster and distinguished
difference, before the same joint validity mask. -/
noncomputable section
namespace XuGap.ActualStationaryCountableDecoratedDifference948
universe u v w
variable {A:Type u} [NormedRing A] [NormOneClass A]
variable {Γ:Type v}

def Choices (Γ:Type v):ℕ→Type v
 | 0=>PUnit
 | n+1=>Γ×Choices Γ n

def read : (n:ℕ)→(ℕ→Γ→A)→Choices Γ n→A
 | 0,_,_=>1
 | n+1,f,p=>f 0 p.1*read n (fun i=>f (i+1)) p.2

def price (r ε:ℝ):ℕ→ℝ
 | 0=>0
 | n+1=>ε*r^n+r*price r ε n

theorem price_nonneg (r ε:ℝ) (hr:0≤r) (hε:0≤ε) (n:ℕ):0≤price r ε n:=by
  induction n with
  | zero=>simp [price]
  | succ n ih=>exact add_nonneg (mul_nonneg hε (pow_nonneg hr _)) (mul_nonneg hr ih)

theorem price_exact (r ε:ℝ) (n:ℕ):price r ε (n+1)=(n+1:ℕ)*ε*r^n:=by
  induction n with
  | zero=>simp [price]
  | succ n ih=>
    rw [price,ih,pow_succ]
    push_cast
    ring

variable {X:Type v} {Y:Type w}
theorem product_majorant (f:X→ℝ) (g:Y→ℝ) (C D:ℝ)
    (hf:∀x,0≤f x) (hg:∀y,0≤g y)
    (hfs:Summable f) (hgs:Summable g)
    (hF:∑'x,f x≤C) (hG:∑'y,g y≤D):
    Summable (fun p:X×Y=>f p.1*g p.2) ∧
      (∑'p:X×Y,f p.1*g p.2)≤C*D:=by
  have hrow(x:X):Summable (fun y:Y=>f x*g y):=hgs.mul_left _
  have hsum:Summable (fun x:X=>∑'y:Y,f x*g y):=by
    simp_rw [tsum_mul_left]
    exact hfs.mul_right _
  have hS:Summable (fun p:X×Y=>f p.1*g p.2):=
    (summable_prod_of_nonneg (fun p=>mul_nonneg (hf p.1) (hg p.2))).mpr ⟨hrow,hsum⟩
  refine ⟨hS,?_⟩
  rw [hS.tsum_prod]
  simp only [tsum_mul_left,tsum_mul_right]
  exact mul_le_mul hF hG (tsum_nonneg hg) (hF.trans' (tsum_nonneg hf))

theorem row_comparison (n:ℕ) (f g:ℕ→Γ→A) (r ε:ℝ)
    (h:∀i<n,
      (Summable (fun x=>‖f i x‖) ∧ (∑'x,‖f i x‖)≤r) ∧
      (Summable (fun x=>‖g i x‖) ∧ (∑'x,‖g i x‖)≤r) ∧
      (Summable (fun x=>‖f i x-g i x‖) ∧ (∑'x,‖f i x-g i x‖)≤ε)):
    (Summable (fun p:Choices Γ n=>‖read n f p‖) ∧ (∑'p,‖read n f p‖)≤r^n) ∧
    (Summable (fun p:Choices Γ n=>‖read n f p-read n g p‖) ∧
      (∑'p,‖read n f p-read n g p‖)≤price r ε n):=by
  induction n generalizing f g with
  | zero =>
    simp only [Choices,read,pow_zero,price,norm_one,sub_self,norm_zero]
    constructor
    · exact ⟨(hasSum_fintype _).summable,by rw [tsum_fintype];simp⟩
    · exact ⟨summable_zero,by simp⟩
  | succ n ih =>
    let f' (i:ℕ):Γ→A:=f (i+1)
    let g' (i:ℕ):Γ→A:=g (i+1)
    obtain ⟨⟨hP,hPb⟩,⟨hD,hDb⟩⟩:=ih f' g' (fun i hi=>h (i+1) (Nat.succ_lt_succ hi))
    obtain ⟨⟨hf,hfb⟩,⟨hg,hgb⟩,⟨hd,hdb⟩⟩:=h 0 (Nat.zero_lt_succ n)
    obtain ⟨h1,h1b⟩:=product_majorant (fun x:Γ=>‖f 0 x‖) (fun q:Choices Γ n=>‖read n f' q‖) r (r^n)
      (fun _=>norm_nonneg _) (fun _=>norm_nonneg _) hf hP hfb hPb
    obtain ⟨h2,h2b⟩:=product_majorant (fun x:Γ=>‖f 0 x-g 0 x‖) (fun q:Choices Γ n=>‖read n f' q‖) ε (r^n)
      (fun _=>norm_nonneg _) (fun _=>norm_nonneg _) hd hP hdb hPb
    obtain ⟨h3,h3b⟩:=product_majorant (fun x:Γ=>‖g 0 x‖) (fun q:Choices Γ n=>‖read n f' q-read n g' q‖) r (price r ε n)
      (fun _=>norm_nonneg _) (fun _=>norm_nonneg _) hg hD hgb hDb
    have hp(p:Choices Γ (n+1)):‖read (n+1) f p‖≤‖f 0 p.1‖*‖read n f' p.2‖:=norm_mul_le _ _
    have hdp(p:Choices Γ (n+1)):
      ‖read (n+1) f p-read (n+1) g p‖≤
      ‖f 0 p.1-g 0 p.1‖*‖read n f' p.2‖+‖g 0 p.1‖*‖read n f' p.2-read n g' p.2‖:=by
      change ‖f 0 p.1*read n f' p.2-g 0 p.1*read n g' p.2‖≤_
      rw [show f 0 p.1*read n f' p.2-g 0 p.1*read n g' p.2=
        (f 0 p.1-g 0 p.1)*read n f' p.2+g 0 p.1*(read n f' p.2-read n g' p.2) by noncomm_ring]
      exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    have hps:Summable (fun p:Choices Γ (n+1)=>‖read (n+1) f p‖):=
      Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hp h1
    have hds:Summable (fun p:Choices Γ (n+1)=>‖read (n+1) f p-read (n+1) g p‖):=
      Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hdp (h2.add h3)
    refine ⟨⟨hps,?_⟩,⟨hds,?_⟩⟩
    · exact (hps.tsum_le_tsum hp h1).trans (by rwa [pow_succ,mul_comm])
    · apply (hds.tsum_le_tsum hdp (h2.add h3)).trans
      change (∑'p:Γ×Choices Γ n,(‖f 0 p.1-g 0 p.1‖*‖read n f' p.2‖+‖g 0 p.1‖*‖read n f' p.2-read n g' p.2‖))≤ε*r^n+r*price r ε n
      rw [h2.tsum_add h3]
      exact add_le_add h2b h3b

theorem valid_countable (n:ℕ) (f g:ℕ→Γ→A) (r ε:ℝ)
    (h:∀i<n,
      (Summable (fun x=>‖f i x‖) ∧ (∑'x,‖f i x‖)≤r) ∧
      (Summable (fun x=>‖g i x‖) ∧ (∑'x,‖g i x‖)≤r) ∧
      (Summable (fun x=>‖f i x-g i x‖) ∧ (∑'x,‖f i x-g i x‖)≤ε))
    (valid:Choices Γ n→Prop) [DecidablePred valid]:
    Summable (fun p=>if valid p then ‖read n f p-read n g p‖ else 0) ∧
      (∑'p,if valid p then ‖read n f p-read n g p‖ else 0)≤price r ε n:=by
  obtain ⟨_,hs,hb⟩:=row_comparison n f g r ε h
  have hd(p:Choices Γ n):(if valid p then ‖read n f p-read n g p‖ else 0)≤‖read n f p-read n g p‖:=by
    split <;> simp [norm_nonneg]
  have hp:Summable (fun p=>if valid p then ‖read n f p-read n g p‖ else 0):=
    Summable.of_nonneg_of_le (fun p=>by split <;> simp) hd hs
  exact ⟨hp,(hp.tsum_le_tsum hd hs).trans hb⟩

end XuGap.ActualStationaryCountableDecoratedDifference948
end
#print axioms XuGap.ActualStationaryCountableDecoratedDifference948.product_majorant
#print axioms XuGap.ActualStationaryCountableDecoratedDifference948.row_comparison
#print axioms XuGap.ActualStationaryCountableDecoratedDifference948.price_exact
#print axioms XuGap.ActualStationaryCountableDecoratedDifference948.valid_countable
