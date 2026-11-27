# Native AP heat controller with noncommuting slice weight

Same actual Stage25 physical fixed N_s=6,N_t=6,beta8, normalized each unmasked Wilson link by its Haar mass W0=.03353562332317455, and the marked raw clipped F by the same W0 (not by F's smaller mass). Thus T=M K M and Delta=M C M both have the same overall transfer units; six-step AP ratios unchanged. V=M² is the actual Wilson+Majorana slice multiplication; it need not commute with link irrep projectors or K. P_n is the masked edge Peter–Weyl label on the physical space and commutes with bare K and C, not with V.

There is an exact smoothed norm under original AP normalization:
  delta Z / Z = || C^(1/2) V K M T^(3/2) ||_HS² / Tr(T^6),
since V K M=M T and Delta=M C M. Thus C^(1/2) V K is genuinely Hilbert–Schmidt: bounded C,V sandwich physical trace-class K at fixed lattice. This does not suppress high output characters by replacing P_n V K with V P_n K; that step is invalid. The actual normalized low-mode heat weights
  rho_n = Tr(M P_n K M T^5) / Z
are nonnegative and sum exactly 1. Then delta Z/Z=sum_n r_n rho_n, r_n=(-c_n)_+/w_n in the original Wilson units. This is a positive AP transfer spectral ledger, not a raw signed gauge event or a matrix element under a substitute law. Low r2=.00870413,r3=.02549653,r4=.01434197 illustrate why a trace weighted combination, rather than an arbitrary max over many modes, is needed (previous r20 already >10^6).

For the actual high-mode cutoff, physics supplies much stronger smoothing even though V mixes sectors. Let C_{>N}=sum_{n>N}P_n C P_n and let L=ceil((N+1−4)/5). Native site Fock n_max=4. At *both* endpoints, the singlet condition enforces at least one other edge with label >=L. The two sets of incident unmarked bonds are disjoint; therefore 0<=C_{>N}<=d_N I on the actual physical space with
 d_N = [2e^-4/(8pi(N+2) W0)] [I_(L+1)(8)/I_1(8)]²
for N>=8. This uses the actual two required unmasked Wilson factors and cutoff Fourier bound, not a V commutator. Exact rational checker gives d_44<7.756e-9, d_64<3.087e-13, d_84<1.897e-18. Bessel tail times the two incident factors is factorially small. Exact normalized truncation enclosure:
  S_N := sum_{n<=N} r_n rho_n
  S_N <= delta Z/Z <= S_N + d_N B,
  B := Tr(V T^5)/Tr(T^6).
This is valid without commuting V through any factor. B≥1 because K≤I, and finite at fixed volume. No measured B is claimed; to certify additive tail <=1e-6 it suffices, for example, to verify B<=128.9 at N44, B<=3.23e6 at N64 or B<=5.27e11 at N84, and enclose S_N with independently verified low weights. The positivity of rho_n and Z alone gives neither a useful S_N nor any small meaningful B. For a bare frame alternative with no square roots, B=Tr(V²(KV)^4 K)/Z by writing out five T factors cyclically; direct Tr(VT^5) is canonical and easier to audit.

For D4 on the previously authenticated quiet-cut topology only, split the native ordered mark X=R S as in E07_D4_CUT_REPAIR_ERROR. Each normalized positive source moment has exactly the same truncation principle: Tr(Delta_{>N} R R†)/Z <= d_N Tr(V R R†)/Z, similarly S†S. Finite if R,S are Hilbert–Schmidt (e.g. with strict transfer gaps), but need actual normalized finite source enclosures and an actual chosen split; source-free rho_n cannot stand in for signed D4. The smallest sufficient deliverables are (i) cut/normalization pin, (ii) interval on B and low weighted sum S_N for vacuum, (iii) same-normalization low weighted positive moments and V-weighted tails for original D4. No numeric small D4 error or source/Z evaluation, no sampling/Git.
