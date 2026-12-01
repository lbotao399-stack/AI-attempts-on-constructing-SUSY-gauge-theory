# Spatial-link sensitivity fixes the numerator rate at the prescribed time

Let $S=D_m^{-1}$ at the positive endpoint $m=1/2592$, $M=\log(1+m)$, with $E=(S+\gamma_5S\gamma_5)/2$ and $O=(S-\gamma_5S\gamma_5)/2$. Use the normalized positive physical vacuum $\mu$, the original fixed-point two-history numerator kernel $K_P$, and $t=N/3$. At every fixed $K_0>0$, $\beta=4\log N/K_0$, its two sign parts $(K_P)_\pm=\max(\pm K_P,0)$ satisfy
$$
 \lim_{\substack{N\to\infty\\3\mid N}}
 \frac1N\log\frac{\iint (K_P(t))_\pm\,dW(U)dW(V)}{Z_N^2}
 =-\frac23\log(2593/2592).                                           \tag{1}
$$
The local estimate below holds for any fixed positive $m$. For a spatial nearest neighbor $y=x+\hat i$ on the point-source slice, and any sink site $z$, all sufficiently large periods satisfy
$$
 \mathbb E_\mu\|O_{zx}\|_{\rm HS}
 \le C_m e^{C_m\beta}
    \mathbb E_\mu\big(\|E_{zx}\|_{\rm HS}+\|E_{zy}\|_{\rm HS}\big).  \tag{2}
$$

**The flat source edge.** In the infinite identity gauge field, the local on-site blocks are $S_{xx}=S_{yy}=aI$ and spatial neighbors are $S_{yx}=bI+c\gamma_i$, $S_{xy}=bI-c\gamma_i$, with identity in color. Translation, axis reflection and permutation give these forms. Equivalently the momentum symbol is $(d-i\sum_j\gamma_j\sin p_j)/(d^2+\sum_j\sin^2p_j)$ with $d=m+\sum_j(1-\cos p_j)$, summing over four momentum axes. The zeroth-site equation gives
$$
 (4+m)a-4(b-c)=1,\qquad \frac1{8+m}<a<\frac1m,\qquad a>|b-c|.
$$
Indeed $a$ is the Brillouin-zone mean of $d/(d^2+\sum_j\sin^2p_j)$. The upper bound is strict almost everywhere since $d>m$ there. For the lower bound, $d(8+m-d)=d\sum_j(1+\cos p_j)>\sum_j\sin^2p_j$ almost everywhere. The two inequalities on $a$ yield $a-(b-c)=(1-ma)/4>0$ and $a+(b-c)=((8+m)a-1)/4>0$.

Fix a small tolerance depending only on $a-|b-c|$ and $m$. There is a fixed open patch event on which these four actual blocks differ from their flat values by less than that tolerance, uniformly over all exterior links. Write $D_m=(4+m)I-H$. Each axis contributes one unitary to $H$, so $\|H\|\le4$. The inverse expansion through degree $L$ has tail norm at most $m^{-1}[4/(4+m)]^{L+1}$ both on the physical torus and on the infinite flat lattice. Choose $L$ large enough, then require all fundamental bonds within $L+2$ steps of the edge to lie in a sufficiently small fixed neighborhood of identity. The finitely many retained hops agree within the remaining tolerance by continuity. When $N>2L+6$, the short paths between these equal-time source endpoints have zero temporal winding, including when their patch crosses the fermion seam. The number of links in the event and its open Haar volume depend only on $m$.

**The derivative on that edge.** For each coordinate color plane take the real skew generator $J$ with entries $1,-1$ on its two off-diagonal slots. Vary the adjoint link $R$ by $\dot R=JR$ using its fundamental group lift. In the flat template the two derivative blocks are $\dot D_{xy}=-(I-\gamma_i)J/2$, $\dot D_{yx}=(I+\gamma_i)J/2$. In $\dot S=-S\dot D S$ take the chiral-even part of the output columns $x,y$. Terms using $E_{zx},E_{zy}$ on the left have norm at most $C_m(\|E_{zx}\|+\|E_{zy}\|)$. The two remaining terms, evaluated with the flat **right** source blocks, are
$$
 -\tfrac12[(b-c)O_{zx}+aO_{zy}]\gamma_i J,\qquad
 -\tfrac12[aO_{zx}+(b-c)O_{zy}]\gamma_i J .
$$
The left blocks here are the interacting ones. On the open patch, replacing the right blocks and the link derivative by their actual values changes this pair by at most a constant times the chosen tolerance times $\|O_{zx}\|+\|O_{zy}\|$. The displayed two-by-two scalar matrix has least singular value $a-|b-c|>0$. The three generators satisfy $\sum_{J\;\mathrm{color\ planes}} JJ^*=2I_3$, while $\gamma_i$ is unitary and commutes with each color generator. Summing the squared Hilbert–Schmidt norms over $J$ therefore controls both left odd blocks. Choose the tolerance to absorb the error. On the patch,
$$
 \|O_{zx}\|+\|O_{zy}\|\le C_m\left(\|E_{zx}\|+\|E_{zy}\|
 +\sum_{J\;\mathrm{color\ planes}}(\|\partial_J E_{zx}\|+\|\partial_J E_{zy}\|)\right).
$$
Here and below these block norms are Hilbert–Schmidt norms. [Exact Wilson recurrence and noncommuting derivative checks](check_flat_edge_chirality.py)

**The unrestricted original vacuum.** The oriented Pfaffian $P_m=\operatorname{Pf}(CD_m)$ is positive. The matrices $P_mE_{zx},P_mO_{zx}$ are linear combinations of original undivided cofactors and have bounded degree per link. At fixed exterior the two-component tensor $P_m(O_{zx},O_{zy})$ belongs to a fixed finite-dimensional space of polynomial functions on the patch links. Its integrated norm on the fixed open patch is a norm on that space of restrictions: an analytic polynomial vanishing there vanishes throughout the connected product group. Equivalence with the full Haar integrated norm gives a fixed lower comparison independent of exterior, sink and period. The Wilson weight oscillates on the patch by at most $e^{12L'\beta}$ for its fixed number $L'$ of varied links, since each link is incident to six faces. Consequently the unrestricted odd-block expectation is at most $C_m e^{C_m\beta}$ times its contribution from this event.

For either even block differentiate $P_m E$. At fixed exterior the one-link Haar integral of its derivative norm is bounded by a fixed constant times the integral of its norm, by the same finite-dimensional argument for a fixed generator. The original Wilson weight costs at most $e^{12\beta}$ on that link. Moreover $|\partial_J\log P_m|=|\operatorname{Tr}(S\partial_JD_m)|/2\le C_m$ by the fixed rank of the two hops and $\|S\|\le1/m$. Thus $\mathbb E_\mu\|\partial_JE\|\le C_m e^{12\beta}\mathbb E_\mu\|E\|$ for the selected block. Integrate the patch inequality, bound its right side by the unrestricted even expectations, and apply both comparisons. This proves (2).

**Original numerator at one prescribed lag.** Choose $r=t-1$ and write $h=c_2^B(r)$ for the signed magnetic selfcorrelation in physical vacuum units. In the notation of [the chiral numerator extraction](chiral_numerator_slice.md), $X=E+[c_1^B(r)/h]\gamma_0O$, $n=N^3$, $F=\max_{x,z}\mathbb E_\mu\|X_{zx}\|$, and $A(t)=Z_N^{-2}\iint|K_P(t)|\,dWdW$. Its estimates are
$$
 F\le Cn(1+\beta)^{97}A(t)/h,\qquad
 \max_{x,z}\mathbb E_\mu\|E_{zx}\|\le F[1+C_m n e^{-Mr}/h].
$$
Here the maximum runs over the point-source and sink slices. Since the magnetic clovers are bounded and the original sink sums $n$ terms, $h\le Cn\max_{x,z}\mathbb E_\mu\|S_{zx}\|$. Equation (2) now gives
$$
 A(t)\ge
 \frac{c_m h^2 e^{-C_m\beta}}{n^2(1+\beta)^{97}[1+C_m n e^{-Mr}/h]}.  \tag{3}
$$
The two magnetic temporal-spin diagonals give $h=e^{-Mr+o(N)}$ by the [projected positive-endpoint frequency theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/positive_endpoint_frequency.md). The [two point-source stars](six_clover_inverse_moments_review.md) give each sign part at least $[2\cosh^2(16\beta)]^{-1}$ of $A(t)$. Their log costs, including the fixed patch price, are $o(N)$. Conversely each point-source row in a positive-mass history has magnitude at most $C_m N^{3/2}e^{-M(t-1)}$ on the three placements. [Fieldwise row upper bound](positive_mass_midpoint_curvature.md) These two inequalities establish (1) at $t$ itself. The difference of its two sign masses gives the integrated signed numerator.
