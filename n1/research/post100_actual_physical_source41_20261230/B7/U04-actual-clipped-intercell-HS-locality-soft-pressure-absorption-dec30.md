# Actual clipped intercell square Hilbert-Schmidt cost is absorbed by one enlarged soft spectral pressure
Signed /root/b7_group. New deterministic locality supplier for fc603b77 dimension3 undivided clipped composite receiver and #1787 p=4 soft pressure. No estimate of actual interacting local centered scalar or spectral profile inferred. Exact original admitted uniform microscopic overlap locality (finite-range Wilson plus fixed gap/Marked) is the named donor. Work at fixed actual AP finite torus, original charge-skew A=CD_m, 0≤m≤1, lattice spacing a, actual periodic side d=na. All constants below depend only on original local kernel bounds, fixed true physical separation ℓ>0, and finite chosen commutator order, not n,d,U,m once d contains such separated supports. No new geometry or regulator.

Let S_i be mutually disjoint physical-slot support blocks of actual dimension3 filled labels, whenever i≠j all their native sites have periodic physical distance ≥ℓ. Define X(M) entrywise restriction to union of the offdiagonal S_i×S_j, a contraction in Hilbert-Schmidt norm. Set A_a (skew Takagi singular clipping at a) and K_a=A_a^{-1} as prior fc603b77; low kernel phase arbitrary paired choice, bounds uniform. Let H=[[0,A],[A†,0]] be the Hermitian doubled operator on two copies of original slots, with the same site coordinate for each copy. Spectrum within [-1,1] (original contraction); singular heights appear with ± and fixed multiplicity. Exact admitted exponential locality of A, unitary site-local C, and adjoint gives uniformly
  ||H_{xy}||≤C exp(−c dist_native(x,y))
where block spin/color/copy rank is fixed. In particular for a diagonal site multiplier Φ with |φ|≤1 and |φ(x)−φ(y)|≤C_ℓ a dist_native(x,y), the k-fold derivation ad_Φ^r H has entries (φ(x)−φ(y))^r H_xy; Schur on actual 4-dimensional torus shells, whose cardinal is bounded by corresponding infinite-lattice ball, yields
  ||ad_Φ^r H||op ≤ C_{r,ℓ} a^r, r≥1.                         (1)
This also holds for the AP signs (only magnitudes enter), and for the actual finite torus with short wrap distances; not a comparison to new free operator.

## A higher-commutator shell estimate with rank rather than UV dimension

Fix smooth compactly supported f of real argument, support in {c≤|u|≤C}, and put f_t(λ)=t^-1 f(λ/t), 0<t≤C0. Let n_t count actual complex eigenvalues H (multiplicity) in support band [ct,Ct] and its negative. The rank of f_t(H) is ≤n_t, and
  rank ad_Φ^k f_t(H) ≤ (k+1)n_t
by the exact binomial formula Σ_{j=0}^k(−1)^j binom(k,j) Φ^{k-j} f_t(H) Φ^j. NO comparison of eigenvectors or spacing. For operator norm, use Fourier functional calculus
 f_t(H)=(1/2π)∫ hat f_t(s)e^{isH}ds,
with smooth rapidly decaying Fourier transform. For each fixed integer k, differentiating e^{zΦ} e^{isH} e^{-zΦ}=exp(is e^{zΦ}He^{-zΦ}) k times at z=0 gives by repeated Duhamel ordered integrals a finite sum indexed by compositions r_1+…+r_j=k, r_i≥1, 1≤j≤k, containing unitary e^{iuH} factors and ad_Φ^{r_i}H, coefficient bounded by C_k |s|^j. To verify this without a formal series claim: expand H(z)=H+Σ z^r/r! ad_Φ^r H+… and solve variation of constants for e^{isH(z)}; iterate integral equation through order k (each perturbation is O(z), remainder has no coefficient ≤k); simplex length factor |s|^j/j!, with negative s handled similarly. Unit norm of real-time e^{iuH} holds for Hermitian H. By (1) each composition costs C a^k |s|^j. Since ∫|hat f_t(s)||s|^j ds=t^{-j-1}∫|hat f(s)||s|^j ds and t bounded above, exact norm estimate
  ||ad_Φ^k f_t(H)||op ≤ C_{k,ℓ} a^k t^{-k−1}.
Combining rank with operator norm, NOT ambient 24n^4 rank, gives
  ||ad_Φ^k f_t(H)||HS² ≤ C_{k,ℓ} a^{2k} t^{-2k−2} n_t.      (2)

## Recover intercell HS using actual periodic phase multipliers

If there are no cross-cell pairs, trivial. Otherwise periodic distance≥ℓ implies some coordinate periodic physical distance ≥ℓ/2 (Euclidean metric in 4d; for sup stronger). For each coordinate μ use Φ_{μ,h}(x)=exp(2π i h x_μ/n), h=1,...,M with M=ceil(2d/ℓ) (enlarge fixed constant if needed). Since d≥ℓ/2 in nontrivial case, h/d≤C/ℓ and these multipliers satisfy (1). If coordinate separation Δ∈[ℓ/2,d/2], then |sin πΔ/d|≥2Δ/d≥ℓ/d. Geometric series bounds absolute average exp(2π i hΔ/d) by 1/(M|sin πΔ/d|)≤1/2. Therefore average over h of |Φ(x)−Φ(y)|²≥1; Jensen gives average kth power of this nonnegative quantity ≥1. Average further over four coordinate choices yields ≥1/4 at every cross-cell pair. Since ad_Φ^k M entries multiply exactly by (φ(x)−φ(y))^k, summing squared entries yields
  ||X(M)||HS² ≤4 E_{μ,h} ||ad_{Φ_{μ,h}}^k M||HS²
also for the doubled site-labeled space (restrict any chosen block). This is an arithmetic finite average used only in proof, no random physical frames or Haar change. Apply to f_t(H) and (2):
  a² ||X(f_t(H)_{bottom,left})||HS² ≤ C_{k,ℓ}(a/t)^{2k+2} n_t.  (3)

## True clipped inverse decomposition and low rank

Take a smooth dyadic partition of unity on λ≠0, with fixed smooth low cutoff equal one |λ|≤a and vanishing |λ|≥2a; the complementary high reciprocal function h_a(λ)=(1−χ(λ/a))/λ is sum of dyadic smooth supported f_{t_j}(λ)=t_j^-1 f(λ/t_j) with t_j=2^j a, j≥0, common fixed profile(s) and spectral support t_j/2≤|λ|≤C t_j. Such partition can be defined by telescoping χ(λ/(2^{j+1}a))−χ(λ/(2^j a)); divide by λ. Only finitely many shells meet [-1,1], t_j≤C0. For |λ|>a, high reciprocal is the usual inverse function times cutoff, and the bottom-left H inverse block equals A^{-1} where nonsingular. Therefore the actual clipped K_a equals low remainder R_0 plus Σ_j f_{t_j}(H)_{bottom,left}; by skew Takagi, R_0 supported only singular σ≤2a (including kernel arbitrary low pair phase) with norm≤C/a, rank bounded by actual n(2a), so a²||X(R_0)||HS²≤C n(2a). No smooth dependence of K_a at zeros needed.

Triangle followed by weighted Cauchy (use Σ_j 2^{-j}<∞) and (3) with k=4 give the deterministic estimate
 a² Σ_{i≠j} ||(K_a)_{S_i,S_j}||HS²
 ≤ C_ℓ [ n(2a) + Σ_{q≥0}2^{-9q} n_{t_q} ].                 (4)
Indeed squared shell estimate has exponent2k+2=10, restoring Cauchy weight2^q leaves exponent9. Each nonzero true singular value σ≥2a belongs to only boundedly many shells where t_q∼σ and contributes ≤C(a/σ)^9; low σ contributes O(1). Translate from doubled H multiplicity to original skew pairs (constant factor only), and enlarge interval [a,2a] with constant 2^8. Thus
 a² crossHS² ≤ C_ℓ Σ_{true skew pairs j} min(1,(a/σ_j)^8),  (5)
with min defined one at zero. Also prior low pair count l≤same sum. This is deterministic and uses only actual locality, arbitrary spectral clustering, actual disjoint physical separation. No n^4 loss, no interacting low density, no replacing by a free inverse.

## Absorb in actual single soft pressure of #1787

Prior exact undivided clipped composite bound (B) in fc603b77 has cross exponent r² L² a² crossHS²/4 + c(r,L) l. By (5) this is ≤C_* Σ_j min(1,(a/σ_j)^8) for fixed r,L,ℓ (uniform L is still a genuine selected-coefficient input). On EACH true skew pair, |Pf(A_a)| contributes max(a,σ), and the #1787 p=4 soft determinant rho_b=det((A†A)^4+b^8 I)^(1/16) contributes (σ^8+b^8)^(1/8). Set b=B a, choose constant B≥1. For σ≤a, soft/clip log ratio≥log B. For σ≥a, writing x=(a/σ)^8∈(0,1], concavity gives log(1+B^8 x)/8≥x log(1+B^8)/8. Choose log B≥C_*; then throughout
 |Pf(A_a)| exp(C_* Σ min(1,(a/σ)^8)) ≤ rho_{B a}.
All zero slots retained. This is exactly the existing p=4 soft spectral pressure at ONE larger fixed physical threshold, not a product of different masses or a new physical partition. Its true PowerProfile need only cover b=B a at all y∈(0,1], with uniform constants at one cutoff onset. #1787 free p4 scale remains suitable; actual interacting pressure profile unproved. Thus (B) improves to
  |N(U)| ≤ rho_{B a}(U) r^{-V} exp(r Σ_i |1/2Tr(K_a B_i)−d_i|). (6)
Only actual clipped local centered trace EXPONENTIAL moment under the SAME positive g_beta rho_{B a}/Z_{B a} remains, plus genuine uniform L, selected dimension3 physical coefficients and the original spectral profile/denominator. No intercell exponential moment is needed separately. This does not identify a clipped one-draw vacuum mean with original scalar; subtracting physical mean only cancels first expectations, not absolute trace fluctuation. If actual chosen profile separation depends on period, constants in (1)-(6) depend on its lower bound; no uniform period conclusion without fixed lower ℓ. No higher composite/weight4 or full #1766 claim.

Independent exact prerequisite review: ed3decc6 and fc603b77 narrow conditional ACCEPT D01/U13 (latter peer in progress); U13 da817/6cce only fixed physical far HS second moments, insufficient for unsquared exponential path. This new deterministic (6) removes that particular missing cross-HS premise by locality and existing soft spectral weight, leaving genuine interacting scalar trace source.
