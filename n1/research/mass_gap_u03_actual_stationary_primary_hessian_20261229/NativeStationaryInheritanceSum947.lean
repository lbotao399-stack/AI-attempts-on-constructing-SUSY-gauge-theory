import XuGap.NativeStationaryInheritanceWeight947
namespace XuGap.NativeStationaryInheritanceSum947
noncomputable section
open scoped BigOperators
variable {Y U V Z P Q:Type*}
  [Fintype U] [Fintype V] [Fintype Z] [Fintype P] [Fintype Q]

omit [Fintype P] in
/-- Exact ordinary slot sum after original curl substitutions. Every
ordered degree-k fine slot keeps its own coarse output label. -/
theorem curl_slot_sum (k:ℕ) (Ψ:P→Q→ℝ) (p:Fin k→P)
    (C:ℝ) (_hC:0≤C) (hΨ:∀ p q,0≤Ψ p q) (hrow:∀ p,∑ q,Ψ p q≤C):
    (∑ q:Fin k→Q,∏ i:Fin k,Ψ (p i) (q i))≤C^k:=by
  rw [←Fintype.prod_sum]
  calc
    _≤∏ _i:Fin k,C:=Finset.prod_le_prod (fun i _=>Finset.sum_nonneg fun q _=>hΨ (p i) q)
      (fun i _=>hrow (p i))
    _=_:=by simp

/-- Rooted absolute inheritance in the actual Eq(2) row order.
E_p' and E_h' already contain their actual spatial weights and
Ψ' each own weighted curl displacement. H' is the inherited
original weighted curvature coefficient, not an arbitrary output
fit. No volume or simultaneous cancellation is charged. -/
theorem inherited_row_sum (k:ℕ) (Ep:Y→U→ℝ) (Eh:V→Z→ℝ) (Ψ:P→Q→ℝ)
    (H:U→V→(Fin k→P)→ℝ) (y:Y) (Cp Ch Cψ M:ℝ)
    (_hCp:0≤Cp) (hCh:0≤Ch) (hCψ:0≤Cψ) (hM:0≤M)
    (hp:∀ y u,0≤Ep y u) (_hh:∀ v z,0≤Eh v z) (hψ:∀ p q,0≤Ψ p q)
    (hH:∀ u v p,0≤H u v p)
    (hEp:∑ u,Ep y u≤Cp) (hEh:∀ v,∑ z,Eh v z≤Ch)
    (hΨ:∀ p,∑ q,Ψ p q≤Cψ) (hRow:∀ u,∑ v,∑ p,H u v p≤M):
    (∑ u,Ep y u*(∑ v,∑ p:Fin k→P,H u v p*(∑ z,Eh v z*
      (∑ q:Fin k→Q,∏ i:Fin k,Ψ (p i) (q i)))))≤Cp*Ch*Cψ^k*M:=by
  have hq(p:Fin k→P):0≤∑ q:Fin k→Q,∏ i:Fin k,Ψ (p i) (q i):=
    Finset.sum_nonneg fun q _=>Finset.prod_nonneg fun i _=>hψ (p i) (q i)
  have hZ(v:V)(p:Fin k→P):
      (∑ z,Eh v z*(∑ q:Fin k→Q,∏ i:Fin k,Ψ (p i) (q i)))≤Ch*Cψ^k:=by
    rw [←Finset.sum_mul]
    exact mul_le_mul (hEh v) (curl_slot_sum k Ψ p Cψ hCψ hψ hΨ) (hq p) hCh
  have hV(u:U):
      (∑ v,∑ p:Fin k→P,H u v p*(∑ z,Eh v z*(∑ q:Fin k→Q,∏ i:Fin k,Ψ (p i) (q i))))≤
      M*(Ch*Cψ^k):=by
    calc
      _≤∑ v,∑ p:Fin k→P,H u v p*(Ch*Cψ^k):=
        Finset.sum_le_sum fun v _=>Finset.sum_le_sum fun p _=>mul_le_mul_of_nonneg_left (hZ v p) (hH u v p)
      _=(∑ v,∑ p:Fin k→P,H u v p)*(Ch*Cψ^k):=by simp_rw [Finset.sum_mul]
      _≤_:=mul_le_mul_of_nonneg_right (hRow u) (by positivity)
  calc
    _≤∑ u,Ep y u*(M*(Ch*Cψ^k)):=Finset.sum_le_sum fun u _=>mul_le_mul_of_nonneg_left (hV u) (hp y u)
    _=(∑ u,Ep y u)*(M*(Ch*Cψ^k)):=by rw [Finset.sum_mul]
    _≤_:= (mul_le_mul_of_nonneg_right hEp (by positivity)).trans_eq (by ring)

/-- Actual scale powers from end bounds (L^(5/2),L^(-3/2))
and k actual curl rows L^-2: no factor L^4 from volume. -/
theorem inheritance_scale (L Cp Ch Cψ M:ℝ) (k:ℕ) (hL:0<L):
    (Cp*L^(5/2:ℝ))*(Ch*L^(-3/2:ℝ))*(Cψ*L^(-2:ℝ))^k*M=
      Cp*Ch*Cψ^k*M*L^(1-2*(k:ℝ)):=by
  rw [mul_pow,←Real.rpow_mul_natCast hL.le]
  have h1:L^(5/2:ℝ)*L^(-3/2:ℝ)=L^(1:ℝ):=by rw [←Real.rpow_add hL];norm_num
  have h2:L^(1:ℝ)*L^((-2)*(k:ℝ))=L^(1-2*(k:ℝ)):=by rw [←Real.rpow_add hL];congr 1;ring
  calc
    _=Cp*Ch*Cψ^k*M*(L^(5/2:ℝ)*L^(-3/2:ℝ)*L^((-2)*(k:ℝ))):=by ring
    _=_:=by rw [h1,h2]

end
end XuGap.NativeStationaryInheritanceSum947
#print axioms XuGap.NativeStationaryInheritanceSum947.curl_slot_sum
#print axioms XuGap.NativeStationaryInheritanceSum947.inherited_row_sum
#print axioms XuGap.NativeStationaryInheritanceSum947.inheritance_scale
