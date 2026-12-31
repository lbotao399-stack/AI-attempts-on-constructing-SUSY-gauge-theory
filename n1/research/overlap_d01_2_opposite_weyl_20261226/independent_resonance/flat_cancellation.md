# Exact low versus complement cancellation with two dense auxiliary ends

Issue 908, same authorship and law as [paired cut](paired_cut.md). Here the **unfiltered** mixed reading is zero and the **low** reading is bounded below by a constant times the actual wave, on a separated fixed-level physical test. Nearby configurations have positive original joint probability with arbitrarily small ratio of the unfiltered to low norms. Thus no pointwise comparison by the unfiltered reading, even with an arbitrary finite cutoff-dependent constant, holds for every bounded contracted test. This is a cancellation test, distinct from the earlier [unbounded-cell example](../toron.md).

## 1. A prescribed output test

Use axial direction 0 and the three transverse directions. Fix $s$ sufficiently large that $m=n_s=n_0 d L^s>64$ and the raw-tree comparison below is within its weak range. Let $M=L^{N-s}=n/m$. Work on the retained level with a root at axial coordinate zero. For $R=0,m/8,m/4$ take the sum of the **entire** level-$s$ row $B_s$ over the transverse plane at axial coordinate $R$, with factor $m^{-3/2}$. Transport every color output to the common root along the same prescribed coordinate order using the actual auxiliary links, on a lift with coordinates $0,\ldots,m-1$. Keep all spin signs. Denote these three maps by $F_R$. The endpoints of the first smearing and the union of the latter two are separated in the axial direction even with the fourfold smoothing collars. Fixed field units $a_s^{-3/2}$ on each side would multiply all answers by $a_s^{-3}$. These are bounded linear combinations of the original physical rows at fixed $s,d$. Use the spin block from plus to minus input, and apply a fixed pair of spin covectors giving matrix element one on $\gamma_0 C^{-1}$, possible by unitarity. Retain the color matrix at the common root,
$$
 \mathcal T(w)=P\, F_0\, w(|D|) K C^{-1}
                       (F_{m/8}-F_{m/4})^T\,P^T ,
 \qquad P=(1-{\rm Ad}\,U_{\perp})/2 .                              \tag{22}
$$
Spin covectors are implicit. Here $U_{\perp}$ is a prescribed transverse once-winding level-$s$ loop at that root. $P$ is real, bounded by one and covariant even away from flat fields. The scalar half-trace is gauge invariant and center even. This test uses a winding spectator on the fixed torus and does not claim a compact nonwinding four-space observable. In (22) and below omit the divided notation at a kernel and use the undivided zero two-slot coefficient. Keep higher saturated coefficients. Only the opposite-Weyl block is evaluated, so the ordinary or centered choice gives the same result.

## 2. A flat history in the support

Take constant microscopic links as in the earlier toron with $\phi_0=\pi-\epsilon$ and $\phi_\nu=\pi$ for $\nu=1,2,3$,
$$
        U_\mu=\exp({\rm i}\phi_\mu\sigma_3/(2n)),\qquad
                   0<\epsilon<1/8 .
$$
Choose each sampled array down to $s$ to have the same formula with its own side. Above $s$ all fields are weak by the fixed choice of $s$. Plaquettes are identity and in the raw tree gauge the fine links replicate the coarser ones on crossings, because the commuting transports on a lifted cell depend only on displacement. No repair or clipping changes the column. All predictors on weak branches are continuous, with strictly positive density on neighborhoods of the chosen arrays by [quartet §5](../quartet.md). This is a choice in the support of the same law. No history reweighting is performed.

In adjoint charge $j=0,\pm1$ the ordinary AP momentum $p_\mu=(2l_\mu+1)\pi/n$ has effective momentum $k_\mu=p_\mu+j\phi_\mu/n$ with the charge labeling of the toron. The signed smoothing with four centered boxes on the normalized wave at a level-$s$ root $X$ gives the scalar
$$
     \sqrt{Z_w/M}\ m^{-2}e^{{\rm i}M p\cdot X}
         \prod_{\mu=0}^3 r_M(k_\mu)^4,\qquad
     r_M(k)=\frac{\sin(Mk/2)}{M\sin(k/2)},\quad r_M(0)=1 .
$$
Indeed each of the four centered convolutions composes across steps by the centered radix expansion of [quartet (33)](../quartet.md). The actual transports for (22) change the phase to $\exp({\rm i}M k\cdot X)$. The real transpose at the right endpoint becomes the adjoint in the charge basis. On this history $P$ removes exactly the neutral color and preserves both charges. In each charged transverse coordinate $k_\nu$ runs over ordinary integer multiples of $2\pi/n$. The plane sum selects $M k_\nu=0$ modulo $2\pi$ and $r_M$ kills every nonprincipal alias. Only $k_\perp=0$ survives. Each projected plane thus has amplitude $\sqrt{Z_w/n}\,r_M(k_0)^4$ times its axial phase.

## 3. An exact single-variable sum

On that fiber $X=-\cos k+{\rm i}\gamma_0\sin k$ is unitary, $k=k_0$, hence for the actual half overlap $c=|\sin(k/2)|$ and $K=-{\rm i}\gamma_0\cot(k/2)$. Put $z=e^{{\rm i}k}$ and $\omega_j=e^{-{\rm i}j\epsilon}$. The allowed $z$ are exactly the $n$ roots of $z^n=\omega_j$. With the specified spin component,
$$
      -{\rm i}\cot(k/2)=\frac{z+1}{z-1}
             =1+\frac{2}{\omega_j-1}\sum_{u=0}^{n-1}z^u .          \tag{23}
$$
The factor $r_M(k)^8$ is a Laurent probability polynomial supported in $[-4(M-1),4(M-1)]$. At axial displacement $r=MR$ equal to $n/8$ or $n/4$, for each exponent $\ell$ of that polynomial one has $1\le r-\ell\le n-1$. Consequently the average of $z^{\ell-r}$ over the roots vanishes. Of the sum in (23) only $u=r-\ell$ survives and has average one. The unfiltered answer for **each** charge on either plane is therefore the same $2Z_w/(\omega_j-1)$. This proves $\mathcal T(1)=0$ exactly.

Take the low spectral interval with $u=a\epsilon/d$. Its only contributing modes have $k=-j\epsilon/n$ in that fiber, with height $\sin(\epsilon/(2n))$. All other heights are outside for sufficiently small $\epsilon$ and large $n$ by the free symbol and the four-sign shifts. The half-trace of the low matrix is
$$
    \boxed{\quad
     \frac{Z_w}{n}\cot(\epsilon/(2n))\,r_M(\epsilon/n)^8
                 [\sin(\epsilon/4)-\sin(\epsilon/8)] .
     \quad}                                                       \tag{24}
$$
For $0<\epsilon<1/8$ it lies between fixed positive multiples of $Z_w$, and its ratio to $Z_w$ tends to $1/4$ as $\epsilon\downarrow0$ uniformly in depth. The same holds with any low mask one on this cluster and zero on the rest. In particular the complement is exactly the negative of this nonzero low matrix. A smooth summed high tail above the growing physical threshold changes the complementary matrix by $O_P(a^P)$ for every $P$ by separation. Since $Z_w^{\pm1}=n^{o(1)}$, the intervening physical modes alone can cancel to that accuracy. Neither a uniform positive lower bound on $Z_w$ nor any claim about the uncontracted full table is needed.

At each such fixed cutoff and $\epsilon$, invertibility and the strict gap at the cut persist on an open tube. All operators and the indicated masks are continuous there for the fixed weak branch. Thus for each $\zeta>0$ the properties $\|\mathcal T(1)\|<\zeta\|\mathcal T(w)\|$ and a positive lower bound by a constant times $Z_w$ persist on some open set of positive joint vacuum probability. This shows why mere suppression of large unfiltered squares does not settle [paired cut (12)](paired_cut.md). At $\epsilon=0$ there are eight zero coordinates, with the full kernel top. The original vacuum has the factor $c^4$ as the two charged quartets approach it. Equations (22)–(24) are on the invertible set only. The tubes can have very small probability. Nothing here shows failure of a normalized signed first-moment limit.
