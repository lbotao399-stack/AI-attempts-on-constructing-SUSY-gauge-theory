# Same-site nonsinglet dumbbell channels are exactly screenable

Use the literal spin-1/spin-2 channels of the doubled same-site adjoint temporal carrier in su2_neutral_temporal_dumbbell.md. Use the original signed-mass canonical Wilson–Majorana transfer \(X=K^{1/2}vF_mK^{1/2}\) (47d2c5de6e57f84328261c47aefac4ae17a6a7fb, signed_mass_transfer_boundary.md). All results apply on the original real bare cap, in particular near its negative pole-scale mass when that mass belongs to the cap. Neither a fieldwise positive sea sign nor a different Gauss projector is used.

## 1. No mass-independent positive electric-flux gap for these static charges

One spatial site has six one-particle canonical Majorana occupation modes: two spin polarizations of the real adjoint. The local SU(2) representation is
\[
 {\cal F}_x=\Lambda^*(V_1\oplus V_1)
 = (2V_0\oplus2V_1)^{\otimes2}
 =8V_0\oplus12V_1\oplus4V_2 .
\]
The first equality is the canonical full exterior Fock representation, not the Euclidean twelve-component Grassmann space counted as twelve independent creation operators. For one spin species, exterior degrees zero and three are singlets and degrees one and two are adjoints. Then \(V_1\otimes V_1=V_0\oplus V_1\oplus V_2\).

For \(j=1\), choose the local one-particle triplet of a fixed spin polarization. For \(j=2\), choose the symmetric traceless color part of the two-particle subspace with one particle in each polarization. Coupling either space to the static dual carrier \(V_j^*\) at the same site gives an exact singlet under the combined endpoint Gauss action. Tensor with the constant function of **all spatial links** and empty neutral occupations at other sites. The resulting charged state is a nonzero physical invariant in the very same charged Hilbert space as the dumbbell. Every link is in spin zero. Hence the spatial electric Casimir (locally at the site or globally) has zero energy on that charged state, and the product convolution \(K\) has its maximal eigenvalue there, exactly as in the neutral sector. An inequality giving a strictly positive electric cost solely from carrier \(j>0\) is false. This is not a claim that the full interacting static-charge Hamiltonian has zero energy, since its \(A=vF_m\) does not preserve this pure state.

## 2. Genuine one-step screened-channel form comparison, without Casimir or volume loss

Let \(|0_x\rangle\) be the local Fock vacuum and \(\{|j,a\rangle\}\) the chosen \(j\)-multiplet above. The local partial isometry
\[
 S_j=\frac1{\sqrt{2j+1}}\sum_{a}
       (|j,a\rangle\langle0_x|)\otimes e_a^*
\]
maps the neutral physical space to the combined charged physical space, identity on spectators. Its selected onsite projector is \(P_{j,\rm scr}=S_jS_j^*\), and \(S_j^*S_j=P_{0_x}\). Both are gauge equivariant. Fermionic parity of \(S_j\) does not affect the even operator form; any ordering sign of a physical source is kept in its original amplitude. The intertwiner is independent of all gauge links, so \(K_j^{1/2}S_j=S_jK_0^{1/2}\) exactly. This differs from an open-link Wilson charge isometry, for which this identity and a uniform relative form bound are false.

There exists \(C_j<\infty\), uniform in volume, \(\beta\) and real masses in the original compact cap, with
\[
 S_j^* X_j S_j\preceq C_j X_0,\qquad
 S_j X_0 S_j^*\preceq C_j X_j .
\]
To prove it, use \(F_m=\mathscr B^\dagger\mathscr B\) with
\(\mathscr B=M_b^{1/2}e^{R^\dagger}\), \(M_b=\det b\,\Gamma(b^{-1})\).
At a fixed spatial link field, \(v\) is scalar and cancels from both relative comparisons. Conjugation by \(e^{R^\dagger}\) shifts an annihilation operator by a linear creation operator with one-particle coefficient bounded by \(\|A_{\rm can}\|\); higher commutators vanish. The subsequent occupation conjugation maps creation and annihilation tests by \(b^{-1/2}\) and \(b^{1/2}\), respectively, and its scalar determinant cancels. The original canonical bounds on \(b^{\pm1/2}\) and \(\|A_{\rm can}\|\) control these transformed CAR norms in the **full** spatial Fock space. Each \(|j,a\rangle\langle0_x|\) and its adjoint are fixed-degree polynomials in only the six onsite modes (the vacuum projector is the product of the six number-complements). Thus \(\mathscr B S_j\mathscr B^{-1}\) and \(\mathscr B S_j^*\mathscr B^{-1}\) have volume-free bounds; the finite carrier coefficients cost only a constant. This gives the corresponding pointwise \(A\) inequalities. Apply the exact common kinetic sandwich through the \(K\)-intertwining identities. No comparison of transfer powers is used or follows.

## 3. What the original dumbbell corners feed into this bound

For a plaquette \(U=qI+i w\cdot\sigma\), the actual adjoint corner is the real matrix
\((q^2-|w|^2)I+2ww^T-2q[w]_\times\), in the stated convention \(v\cdot\sigma\mapsto U(v\cdot\sigma)U^{-1}\). Its spin-1 carrier is \(-2q[w]_\times\), with the **same color vector** \(w\) as an original fundamental magnetic clover leaf, times the additional scalar \(q\). Its spin-2 carrier is \(2(ww^T-|w|^2I/3)\). These are genuine nonzero original color channels, not artificial adjoint source choices. In a charged one-step interval write the original corner maps as \(B_{j,1},B_{j,2}\), in the consistent canonical transfer basis. Inserting \(P_{j,\rm scr}\) at both boundary slots is an exact orthogonal **component** of the original \(j\)-channel, together with the other three projector terms; it does not replace the loop by this component. The screened-screened component of the marked trace has the bound
\[
 \left|\operatorname{Tr}\bigl({\cal A}^*B_{j,2}^*P_{j,\rm scr}
             X_j P_{j,\rm scr} B_{j,1}{\cal B}\bigr)\right|
 \le C_j\,
     \|X_0^{1/2} S_j^* B_{j,2}{\cal A}\|_{\rm HS}
     \|X_0^{1/2} S_j^* B_{j,1}{\cal B}\|_{\rm HS}.
\]
This holds for the actual neutral half-amplitudes \(\mathcal A,\mathcal B\) whenever those original traces are defined, preserving signed thermal normalization upon dividing both sides by the original \(Z_N\). It pays the projected charged propagation by **neutral local marked norms** with no exterior charge partition and no kinetic Casimir loss. For the spin-1 color factor \(S_1^* B_{1}\) is a gauge-invariant local vacuum-projected annihilator with coefficient proportional to \(q w\) in the ordinary state-space placement. The corresponding original clover uses \(w\), has all leaves and its own coherent placement. One must not replace either neutral norm in the bound by the prescribed complete clover current norm without transporting those precise placement and occupancy factors, or establishing a separate relative estimate. If moving from the \(T\) to \(X\) convention, use the original neutral/charged polar unitaries to transport **both** corner maps and the chosen projector; conjugating only one does not represent the same path. The same step does not control leakage from the screened subspace over a nonempty multi-step interval, or a remaining unscreened projector term. It does not give a full Wronskian-relative bound or increase the score.

## 4. A convergent nonempty all-screened subseries at pole-scale mass

A useful *soft* checkpoint improves the constant and requires no vacuum projection. Let \(L_{1,a}=c_{1,a}^\dagger\). For spin two choose an orthonormal basis of symmetric traceless tensors \(T_a^{uv}\) and
\(L_{2,a}=3^{-1/2}\sum_{u,v}T_a^{uv}c_{1,u}^\dagger c_{2,v}^\dagger\).
Put \(S_j^+=(2j+1)^{-1/2}\sum_a L_{j,a}\otimes e_a^*\) and \(P_j=S_j^+(S_j^+)^*\). The local tensor spin basis is intertwining, so the map is on the original projected Hilbert spaces. It is a contraction: each normalized spin-two tensor has matrix nuclear norm \(\le\sqrt3\), and each CAR monomial has norm at most one. Define \(Q_j=I-P_j\), so \(P_j+Q_j=I\) exactly, even though \(P_j\) is not a projection.

This pure-creation choice gives the explicit strong bound
\[
 Y_j:=(S_j^+)^*X_j S_j^+\preceq\alpha^{-j}X_0,\qquad
 \alpha=2591/2592.
\]
Indeed \(e^{R^\dagger}\) commutes with the \(L_{j,a}\), and the occupation conjugation maps each creation test by \(b^{-1/2}\), which has norm at most \(\alpha^{-1/2}\). The nuclear bound remains valid for the bilinear expression even though the resulting test vectors can mix both original spin species and all positions. The scalar \(v\) and determinant cancel, and the \(K\) identity is exact. In contrast, the reverse direction with annihilations requires the pairing correction of Section 2.

Resolve the exact identity at the two ends and every integer internal junction of a charged interval as \(P_j+Q_j\). The term with \(P_j\) at **all** these checkpoints is precisely \(S_j^+ Y_j^r(S_j^+)^*\), not \(P_j X_j^r P_j\). No commutation with \(X_j\) is assumed. End maps \((S_j^+)^* B_{j,i}\) are bounded (ordinary norm), since the adjoint corner has uniformly bounded matrix entries. With the original bounded canonical source marks **outside** the interval, its finite-volume marked trace divided by \(Z_N\) is bounded by the original exterior bounded source norms times the corner norms and
\[
 \left(\frac{\operatorname{Tr}Y_j^N}{Z_N}\right)^{r/N}
 \le \alpha^{-jr}.
\]
Use the charged-interval Schatten Hölder factorization, and use min–max only on the positive eigenvalues in the thermal trace of \(Y_j\), *not* transfer-power operator order. This bound is for the actual finite AP trace, for either \(j=1\) or \(j=2\), with no replaced exterior partition. In the literal fast-pivot dumbbell of Section 1 of the preceding note, the word coefficient has factor \((4+m)^{-2r}\). On the stated cap
\[
 \alpha^{-j}(4+m)^{-2}<1/15 ;
\]
for instance \(\alpha\ge999/1000\), \(4+m\ge3999/1000\), and \(j\le2\). Thus this genuine **selected non-singlet component** on nonempty intervals has a convergent temporal sum, exponentially small tails above logarithmic length even after polynomial root/time counts, at the true physical thermal normalization and near-pole mass. Terms containing \(Q_j\) have not been bounded; this exact decomposition does not imply the full \(j\)-carrier obeys the same estimate.

To use the estimate **directly** relative to a prescribed original reflected current rather than its physical vacuum, the two new half-amplitudes involve \(Y_j^{r/2}(S_j^+)^* B_{j,i}\mathcal A\) instead of \(X_0^{r/2}\mathcal A\). The one-step bound converts only to the exact neutral *marked* norms of Section 3. For \(r>1\) the spectral min–max above does not compare these source-specific half-amplitudes. Placements crossing an original source slot would need the original coherent contact order and are not included.

### Why gauge-independent onsite screeners cannot exhaust the charged carrier

This incompleteness is structural. Any local gauge-independent intertwiner acting trivially on spatial links maps \({\cal F}_x\) into \({\cal F}_x\otimes V_j^*\) equivariantly, so its local total-spin image is at most 2. The latter tensor product also contains \(V_{2+j}\), since \({\cal F}_x\) has a spin-two summand. This part is nonempty **on the actual charged Gauss space**: matrix coefficients of a plaquette based at \(x\) in a link representation \(\ell\ge(2+j)/2\) transform by conjugation under the group at \(x\), hence contain spin \(2+j\); contract that multiplet with the matching local Fock-carrier multiplet and leave all other sites gauge invariant. Even the literal corner is not constrained to the screened image: start with a neutral spin-two local occupation contracted with a plaquette spin-two coefficient, and inject the corner using a different plaquette based at \(x\) with disjoint edges. The spin-\(j\) corner coefficients span \(V_j\) by covariance and their explicit nonzero values. Independence of the two link words supplies their tensor product, whose highest-spin projection paired against the onsite Fock and carrier is nonzero. Thus taking many onsite intertwiners does not automatically eliminate the remaining \(Q_j\) terms; true electric/Fock mixed histories must still be estimated.
