# The adjoint Majorana contribution to the pressure at physical running

OpenAI Codex for Li Botao. On the original thermal cubic $N^4$ torus set $V=N^4$, $g^2=K/\log N$, $\beta=4/g^2$, $K>0$. Give each spatial plaquette stiffness $s$ and each temporal plaquette stiffness $b$, with both in $[c\beta,C\beta]$ for fixed $0<c<C$. Use the original signed canonical Majorana partition $Z_m(s,b)$ and the pure gauge partition $Z_{\rm g}(s,b)$ with identical probability Haar measures. For any real bare masses $m_N\to0$ in the transfer interval,
$$
 \lim_{N\to\infty}\frac1V\log\frac{Z_{m_N}(s,b)}{Z_{\rm g}(s,b)}
 =3\int_{[-\pi,\pi]^4}\log\!\left[
    \left(\sum_{\mu\;{\rm axes}}(1-\cos p_\mu)\right)^2
       +\sum_{\mu\;{\rm axes}}\sin^2p_\mu\right]\frac{d^4p}{(2\pi)^4}.
                                                                    \tag{1}
$$
The same normalization of $P_m=\operatorname{Pf}(CD_W(m))/\operatorname{Pf} C$ is used for the finite integral and the free symbol on the right. Any source-independent change of field normalization common to all stiffnesses cancels in their pressure differences. In particular (1) includes $m_N=-b_1 g^2$ for every fixed $b_1>0$, and proves equality up to $o(1)$ per lattice site of the signed and pure *changes* in pressure between any two such stiffness pairs.

**Two positive zero-mass comparisons.** Work initially at $m=0$ and put $E$ equal to the sum of all original unweighted plaquette defects. At bare zero the normalized charge Pfaffian $P_0$ is nonnegative by continuation from positive mass. Write $\mu$ for the pure gauge probability at $(s,b)$ and $\nu$ for the probability with the $P_0$ insertion. Under both laws,
$$
 \mathbb E E/V\le C_{c,C,K}/\beta.                                 \tag{2}
$$
Indeed lower both stiffnesses by $u=c\beta/2$ simultaneously. The logarithm of the partition ratio bounds $u\mathbb E E$ by Jensen under each positive law. The tree-ball lower and open-temporal-chain upper bounds in the [pressure estimate](physical_running_pressure.md) apply at these stiffnesses by monotonicity of the pure integral and its signed-to-pure comparison (1) there. They give log ratio at most $C V+C(N^3+1)\log\beta$, proving (2). Translation invariance of each plaquette type follows because moving the thermal seam is a site-sign change, preserving the vacuum. Each of the six plaquette families has $V$ translates, and its defect is nonnegative; therefore (2) controls each plaquette separately.

Under $\mu$ the [one-link interpolation and cube gap proof](sign.md) applies with constant tensor weight $1$ and $d_0=d_0(C\beta)$: every staple has strength at most $6C\beta$, as required in its one-link argument. Under $\nu$ the same theorem applies with its original weight $P_0$. Let $G$ be its good event $H_0>d_0 I$, with $H_0$ the Hermitian part of $D_W(0)$. The local cube estimates give $\mu(G),\nu(G)\ge1-\varepsilon$, $\varepsilon\to0$, $1/d_0\le C'(1+\beta)$. The accretivity inequality on $G$ gives $s_{\min}(D_W(0))\ge d_0$.

**The trace logarithm.** If $u>0$, the [all-field heat comparison](../mass_root/physical_low_rank.md) at $m=0$ gives at most $CV(N^{-4}+u^2)$ singular values at most $u$ for $0<u\le1$, counting full multiplicity. Replace every singular value below a fixed $0<r<1$ in $\log P_0$ by $r$. On $G$, integration of this counting bound against $du/u$ from $d_0$ to $r$ bounds the change per site by
$$
 C\{r^2+N^{-4}\log^+(r/d_0)\}.                                    \tag{3}
$$
The clipped log per site is bounded for all configurations by a constant depending on $r$, since $\|D_W(0)\|\le9$. With the constant unitary charge matrix, $\log P_0=\tfrac14\operatorname{Tr}\log(D_W^\dagger D_W)$ on $G$. For each fixed $r$, uniformly approximate the clipped real logarithm on $[0,81]$ by polynomials. The normalized trace of each power is a finite sum per site of closed Wilson hop words. Once $N$ exceeds their lengths no word winds. With each adjoint transport replaced by identity these traces equal the free ones. The expected error of each word under either law is bounded by $C_{\rm word}/\sqrt\beta$: fill the loop with a fixed number of elementary squares, telescope, and use (2) and the corresponding chord estimates. Conditioning on $G$ changes every such bounded expectation by $O(\varepsilon)$. The free normalized trace of the clipped logarithm tends to the flat Brillouin integral by ordinary Riemann convergence, also with the half-shifted thermal frequencies. It has multiplicity twelve per site; the prefactor $1/4$ gives the factor three in (1). The free symbol is bounded below by a positive multiple of $|p|^2$ near zero and strictly positive on its complement, so the clipped integral tends to the displayed integral as $r\downarrow0$.

Put $L=\log P_0$ where $P_0>0$. Jensen conditioned on $G$ gives
$$
 \log\mathbb E_\mu P_0\ge\log\mu(G)+\mathbb E_\mu[L\mid G].
$$
For the upper bound, the nonnegative relative entropy of $\nu$ with respect to $\mu$ gives $\log\mathbb E_\mu P_0\le \mathbb E_\nu L$. This expectation exists at fixed volume since $x\log x$ extends continuously to zero. It is bounded above by the clipped trace logarithm, including off $G$. Use (3) on the lower side, then let $N\to\infty$ and $r\downarrow0$ to prove (1) at zero mass.

**Return to the physical signed law.** The [canonical transfer comparison, equations (2)–(6)](../../../stage35_followup_20261124/sources/signed_mass_transfer_boundary.md) retains exactly the same spatial and temporal Wilson factors at either mass. In the one-slice Fock density the comparison reduces to the product over unoccupied modes of the ratios $(b_i+m)/b_i$, with $1\le b_i\le7$ and at most $6N^3$ modes. The mass-independent pair factors give a congruence. Comparing transfer eigenvalues by min–max, raising to the $N$th power and summing yields
$$
 \left|V^{-1}\log[Z_{m_N}(s,b)/Z_0(s,b)]\right|\le 6\max\{|\log(1-|m_N|)|,\log(1+|m_N|)\}.
$$
This tends to zero uniformly in the two positive stiffnesses. It is a vacuum pressure comparison at the original signed denominator. Derivatives with physical gluino sources and the interacting Ward zero still require their own bounds.
