# Local low-singular-mode profiles and source minors at negative Wilson mass

This calculation concerns the actual **unlifted** adjoint Wilson operator on the unfluxed thermal cubic four-torus, with $V=N^4$, $N\ge3$, four spinor and three color components per site, and the conventions of [the canonical Wilson source estimate, (1)–(9)](../../../stage41_physical_20261125/sources/complete_canonical_curvature_bound.md). It supplies a local profile factor for C14. Translation invariance improves this factor after integration against two explicit positive measures.

## Local and spatially averaged projectors

Write $D=D_W(m)$, $H=\operatorname{Re}D-mI=\tfrac12\sum_\mu(T_\mu-I)^\dagger(T_\mu-I)$, and let $P_R$ and $P_L$ project onto singular values at most $\epsilon\ge0$ for $|D|$ and $|D^\dagger|$ respectively. The shifts include the actual thermal seam. Put $q=\epsilon-m$. If $q<0$, both subspaces vanish. For either projector $P$ and every vector in its range,
$$
 \langle v,Hv\rangle\le q\|v\|^2 .
$$
Indeed $|\langle v,Dv\rangle|\le\epsilon\|v\|^2$ on the right subspace. The same argument uses $D^\dagger$ on the left.

Let $c=505/384$. For every $s>0$ and every unit spin/color test $e$ supported at one site, the cited periodic heat-kernel majorization gives
$$
 \|(H+s)^{-1/2}e\|^2\le c+(Vs)^{-1}.
$$
The term $(Vs)^{-1}$ counts the periodic comparison zero momentum. Its presence permits arbitrary temporal adjoint holonomy in the true operator. Taking the supremum of $|\langle e,v\rangle|$ over unit vectors in $\operatorname{ran}P$, using $H+s$ on $v$ and its inverse on $e$, gives
$$
 \|Pe\|\le h_q:=\min\{1,\sqrt{cq}+V^{-1/2}\}.
 \tag{1}
$$
For $q>0$ minimize $(q+s)(c+1/(Vs))$ at $s=\sqrt{q/(cV)}$ and take its square root. For $q=0$ take $s\downarrow0$.

The min–max principle gives $\operatorname{rank}P\le\#\{\lambda(H)\le q\}$. Trace the heat-kernel estimate with its twelve spin/color channels. Each walk has norm-one transport and the scalar comparison is periodic. For all $t>0$, using centered momentum representatives $n$,
$$
 \operatorname{rank}P\le12e^{tq}\sum_n e^{-8t|n|^2/N^2}
 \le12 e^{tq}(1+N\sqrt{\pi/(8t)})^4.
$$
The last inequality follows from a one-dimensional decreasing Gaussian sum bounded by its integral on each half-axis. Taking $t=1/q$ gives
$$
 B_q=\min\{12V,\ 12e(1+N\sqrt{\pi q/8})^4\},\qquad
 \operatorname{rank}P\le B_q \quad(q>0).
 \tag{2}
$$
At $q=0$ use $B_0=12$ by taking $t\to\infty$ in the preceding bound. Thus $B_q/V=O(q^2+V^{-1})$. The counting estimate controls the joint number of modes, whereas (1) holds for every site of every background.

The finite-volume term is needed. Take spatial links equal to the identity and constant temporal links $\exp(i\pi\sigma_3/(2N))$. Its temporal winding acts by $-I$ on the two transverse adjoint color directions. The antiperiodic sign cancels on these directions. Their covariantly constant spinors span eight complex zero modes of $D_W(0)$, each extended over the whole torus. The site compression of the zero-mode projector has norm $1/V$.

## Inverse-free bound for a bordered Pfaffian

Let $2n=12V$ and $A=C D$, with $C$ the original unitary charge matrix. Write $\sigma_1\ge\cdots\ge\sigma_n\ge0$ for its singular values listed **once per skew pair**, and $a_k(U)=\prod_{j=1}^{n-k}\sigma_j$. The coefficient $P_{m,F}$ denotes the Gaussian insertion of $2k$ source rows with the project's normalization. For arbitrary rows stacked into $F$,
$$
 |P_{m,F}(U)|\le a_k(U)\sqrt{\det(FF^\dagger)}.
 \tag{3}
$$
Use the [unitary complementary-minor calculation, §2](../../../stage45_curved_20261124/mass/wilson_mass_normalization.md). If the rows are dependent the insertion vanishes. Otherwise use an orthonormal basis of $\operatorname{ran}F^\dagger$ followed by columns $S$ spanning $\ker F$. Berezin change of variables gives the row volume times $|\operatorname{Pf}(S^T A S)|$. Both rectangular factors bounding this compression have operator norm one. Each of its ordinary singular values is bounded by the corresponding singular value of $A$ by min–max. Their product to power $1/2$ gives $a_k$. This proof also applies when the original Pfaffian is zero. In particular $a_k=0$ if $\dim\ker A>2k$, while the complementary Pfaffian retains the saturated kernel sector if enough rows overlap it.

A local row $f$ selects its low part as $fP_R$, with row norm $\|P_R f^\dagger\|$. This uses $A^\dagger A=D^\dagger D$. On the transposed source leg the same projection is $P_R^T$; equivalently $P_R^T=C P_L C^\dagger$ follows from skewness and unitarity. This keeps both legs of a skew pair. Multilinearity splits any ordinary row into its low and high parts without removing terms in the original polynomial. The gauge-dependent spectral projection is used for the estimate only.

If $r$ of the $2k$ unit one-site rows are low projected, Hadamard's inequality and (1) give $|P_{m,F}|\le a_k h_q^r$. There is a stronger averaged statement. Let $d\gamma$ be the original unnormalized Wilson pure-gauge weight at the chosen coupling. Both $d\gamma$ and $a_kd\gamma$ are translation invariant. Moving the fermion seam through a sitewise sign change preserves all singular values and the traces of translated site projector blocks. For any invariant probability law and any local unit column, even a gauge-dependent one,
$$
 \mathbb E\|Pe_x\|^2\le\mathbb E\operatorname{tr} P_{xx}
 =V^{-1}\mathbb E\operatorname{rank}P\le B_q/V .
 \tag{4}
$$
For $2\le r\le2k$, use Cauchy–Schwarz on two projected rows under the normalized $a_kd\gamma$ law and (1) on the others. With $b_q=\min\{1,B_q/V\}$,
$$
 \int |P_{m,F}|\,d\gamma\le b_q h_q^{\,r-2}\int a_k\,d\gamma .
 \tag{5}
$$
If $\int a_k\,d\gamma=0$, (3) gives (5) directly. Coincident, repeated and separated tests are included. One projected row instead costs at most $\min(h_q,\sqrt{b_q})$. Bounded additional gauge observables cost their supremum. No independence of endpoint profiles is used.

## A positive reference for two projected rows

Take $m=-a$, $0<a\le1/2592$, two low-projected local unit rows, and $2k-2$ ordinary local unit rows. The projectors may be evaluated at $-a$ throughout the pointwise comparison. In the cited canonical estimate (1) take $m'=a$, $\delta=m'-m=2a$, and $H'=H+aI$. For each unprojected row $\|f(H')^{-1/2}\|^2\le c+1/(aV)$. A projected row costs at most $a^{-1/2}\|fP_R\|$. Integrate against the original gauge weight, taking (4) under the invariant positive probability $P_{+a}\,d\gamma/Z_{+a}$. Cauchy–Schwarz for the two projected rows gives
$$
 \boxed{\quad
 \frac{\int |P_{-a,F}|\,d\gamma}{Z_{+a}}
 \le 3^k\bigl(c+1/(aV)\bigr)^{k-1}\frac{b_q}{a},
 \qquad q=\epsilon+a .
 \quad} \tag{6}
$$
Thus for $0\le\epsilon\le K a$, $a\ge N^{-2}$ and fixed $k,K$, the right side is $O_{k,K}(a)$ uniformly in the volume. For example $1/(aV)\le1$ and $b_q\le12e[1+\sqrt{\pi(1+K)/8}]^4 a^2$. This estimate controls a part of the negative-mass numerator using the normalized **positive reference** and without growth from the other fixed local rows. Absolute values include all original minor signs before the bound.

To undo the reference normalization, (6) acquires the ratio $Z_{+a}/Z_{-a}$, bounded in the source by $[(1+a)/(1-a)]^{6V}$. Likewise (5) at physical normalization involves $\int a_k\,d\gamma/Z_{-a}$. The projector bounds and local cofactor argument do not control either ratio on a displacement $a\asymp g^2$ with $Va\to\infty$. Volume scaling of physical source smearing, the actual blocked conditional law, and the normalization of the remaining minors are additional inputs to C14.

## Physical normalization on the enlarged mass window

Apply the [slice comparison](reduction.md) and [canonical source theorem](README.md) at physical mass $-t$, with $\mu=128/V$, $u=t+\mu$, positive background Pfaffian $p_*$ and partition $Z_*$. In addition to the form comparison needed for the canonical rows, $H_*=\operatorname{Re}D_*\ge(t+2\mu)I$. Below the slice threshold this follows from $W_{\rm sp}-t+2u\ge t+2\mu$. Above threshold $W_{\rm sp}-t\ge1024u-t\ge t+2\mu$. The temporal form is positive. Set $c_*=520189/392832$, the proved upper bound on the diagonal of $H_*^{-1}$.

Let $F$ now have two low-projected one-site unit rows of $D_W(-t)$ and $2k-2$ ordinary one-site unit rows. The projection threshold is $\epsilon$, so $q=\epsilon+t$. For each projected row the norm $\|fP_R H_*^{-1/2}\|$ is at most $\|fP_R\|/\sqrt{t+2\mu}$. Each ordinary row pays at most $\sqrt{c_*}$. Apply the canonical source theorem before integration. The positive density $p_*d\gamma/Z_*$ is translation invariant: spatial translations conjugate the slice projection and temporal translations relabel the gauge slices and the fermion seam. Thus (4) bounds the mean square of each projected row under this specific law. Cauchy–Schwarz for the two rows, followed by the partition comparison, gives the original-denominator estimate
$$
 \frac{\int |P_{-t,F}|\,d\gamma}{Z_{-t}}
 \le \frac{Z_*}{Z_{-t}}\,3^k c_*^{k-1}\frac{b_q}{t+2\mu}. \tag{7}
$$
If $N^{-2}\le t\le A N^{-8/5}$, $t\le1/2592$ and $\epsilon\le Kt$, then $b_q\le12e[1+\sqrt{\pi(1+K)/8}]^4t^2$. The slice comparison bounds $Z_*/Z_{-t}$ uniformly in this window, so (7) is $O_{A,K,k}(t)$. This suppresses the low–low component even for arbitrary separation and for bounded gauge spectators of norm one. It retains the original sign and topological saturation through the unnormalized polynomial, with the absolute value taken before integration. The bound concerns local dimensionless source rows and this specified window. The physical source dictionaries, blocked conditional law and full critical trajectory in C14 still require independent control.

Profile and source-minor calculations by the OpenAI Codex C14 profiles agent. The main slice comparison and its separate scope review have their own attribution.

## Independent AI scope review

25 November 2026. OpenAI Codex, separately tasked reviewer for the profile calculation and author of the slice comparison. I checked both left and right singular projectors using the Hermitian part bound on their entire subspaces, including the $q=0$ limit. The heat-trace count includes the thermal holonomy and twelve spin/color channels. A unitary source-row complement proves the cofactor estimate even at a Pfaffian zero. For two projected legs, translation invariance under the relevant positive integration law and Cauchy–Schwarz yield one factor $b_q$ without any independence hypothesis. On the low part of the spatial slice operator, $H_*\ge t+2\mu$ follows from its explicit bump. On the high part $W_{\rm sp}-t\ge1024(t+\mu)-t\ge t+2\mu$; the positive temporal form preserves this lower bound. This verifies the denominator in (7). For $t\ge N^{-2}$ the rank density costs $O_K(t^2)$, giving the claimed $O_{A,K,k}(t)$ local two-leg bound with the original $Z_{-t}$ throughout the stated upper window. The bound supplies no decay with separation. I replayed the companion verifier using **python3 -I -B verify.py**; among the reported checks the flat thermal toron had eight spinful low modes, and the singular skew fixtures retained nonzero saturated coefficients. These finite checks supplement the inequalities above.
