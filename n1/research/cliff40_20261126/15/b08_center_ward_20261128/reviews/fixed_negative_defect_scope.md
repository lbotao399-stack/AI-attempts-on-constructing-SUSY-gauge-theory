# Fixed negative mass, the defect projection and the regulated clover source

Issue 149. Independent review of the [fixed-endpoint calculation](../physical_period/fixed_negative_defect_spectrum.md). The mass is $m=-1/2592$, the four-volume is $V=N^4$, the Wilson stiffness is $\beta=4\log N/K$ with fixed $K>0$, and the temporal spin seam is antiperiodic.

### Compression and multiplicity

Mark faces with $\|I-\operatorname{Ad}U_p\|>\epsilon=1/155520$. Let $P$ project onto the twelve spin-color entries at each site within four lattice steps of their vertices. For $P v=0$ the single-axis Wilson identity and the ordered-shift commutators give
$$
 \|D_{-1}v\|^2\ge \big[1-6(1+2+2)\epsilon\big]\|v\|^2 .
$$
For each unordered pair of axes the spin commutator has coefficient sum one, the two mixed commutators have sum two, and the scalar remainder after extracting the positive $\nabla_j^*H_i\nabla_j$ has sum two. Every remaining path difference uses one elementary face and at most one extra shift. If an endpoint contributes to the quadratic form, this face passes the chord test. The thermal sign cancels around the face. Moving the mass by $1+m$ therefore gives
$$
 \|D_m v\|\ge\left[\sqrt{1-1/5184}-(1-1/2592)\right]\|v\|
 \ge a\|v\|,\qquad a=1/5184 .
$$
This applies the unitary shifts to the full lattice before taking a squared norm. The same inequality holds for $D_m^*$ by changing the sign of the anti-Hermitian Wilson term. [Wilson square and coefficient count](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/mass_root/wilson_curvature_singular_rank.md)

Write $A=D_m^*D_m$, $Q=(I-P)A(I-P)$ on $\operatorname{ran}(I-P)$, $B=(I-P)AP$, and $E=\mathbf1_{[0,a^2/4]}(A)$. Then $Q\ge a^2 I$, and $P$ is injective on $\operatorname{ran}E$ by the preceding form inequality. Hence
$$
 \operatorname{rank}E\le\operatorname{rank}P.
$$
At each $0\le z\le a^2/4$, solving the lower block of $(A-z)u=0$ gives the eliminated component $-(Q-z)^{-1}BPu$. Substitution into the upper block gives exactly $PAP-zP-B^*(Q-z)^{-1}B$ and preserves the nullity. At $z=0$ the ordinary inverse block formula in the calculation follows for an invertible field. Near an isolated real mass zero with $Q>0$, $\det Q>0$ and $\det A=|\operatorname{Pf}(CD_m)|^4$. A zero of order $4k$ of the reduced determinant therefore has Pfaffian crossing parity $k\bmod2$.

### Localization of the entire spectral projection

The bound can be made uniform on all unit vectors in $\operatorname{ran}E$. Let $A_\ell$ be the restriction of $A$ to this subspace and $X=(I-P)|_{\operatorname{ran}E}$. Both $A$ and $Q$ have range two, and $\|A\|\le64$ since each pair of opposite Wilson hops has norm one. On the low subspace,
$$
 QX-XA_\ell=-BP|_{\operatorname{ran}E}.
$$
Put $H=I-Q/64$ on the regular sites and $J=(I-A_\ell/64)^{-1}$ on the low subspace. Then
$$
 X=HXJ-\tfrac1{64}BP|_{\operatorname{ran}E}J,\qquad
 \|H\|\,\|J\|\le \frac{64-a^2}{64-a^2/4}=q<1 .
$$
Iterating gives an absolutely convergent series with terms $-H^k BP|_{\operatorname{ran}E}J^{k+1}/64$. The output of term $k$ vanishes beyond distance $2k+2$ from the marked-site set $\operatorname{supp}P$. For $R\ge3$,
$$
 \left\|\mathbf1_{\{d(\cdot,\operatorname{supp}P)\ge R\}}E\right\|
 \le\frac{\|B\|}{3a^2/4}\,q^{\lceil(R-2)/2\rceil}.
$$
The same series applies to $D_m D_m^*$ and its left low projection. If $P=0$, both low spaces are empty. The estimate controls distance to the union of marked sites and allows arbitrarily strong mixing within that union.

### Source weight

Write $F_j$ for the product of the largest $6V-j$ paired singular amplitudes, $0\le j\le6V$, and $\mathbb E_j$ for expectation in the normalized $F_j$-weighted pure Wilson law. Write $E_{\rm W}=\sum_{p\,\mathrm{faces}}(1-q_p)$ with $q_p=\operatorname{tr}_{\bf2}U_p/2$, and $Y_p=\beta(1-q_p)$. The adjoint chord satisfies $4(1-q_p^2)\le8(1-q_p)$, so every marked face has $Y_p>\beta\epsilon^2/8$. On $E_{\rm W}/V\le\beta^{-1/2}$, a coordinate-ordered tree in boxes of sides between $l$ and $2l$ fills each internal link loop with at most $8l$ faces. Under a uniform translate, each face in this fixed list has mean chord at most $\sqrt{8E_{\rm W}/V}$. The cut links contribute $O(V/l)$. Choosing one translate with no more than the mean trace-norm cost gives
$$
 \|D_m(U')-D_m(I)\|_1\le CV(l^{-1}+l\sqrt{E_{\rm W}/V})
 \le CV\beta^{-1/8},\qquad l=\lfloor\beta^{1/8}\rfloor .
$$
Here $U'$ is the resulting box-root gauge frame. The flat singular gap is $|m|$. The clipped logarithm at $|m|/2$ is Lipschitz with constant $2/|m|$. The trace-norm inequality for ordered singular values followed by omission of $j$ clipped paired factors gives the upper log weight in the calculation. For the lower log weight one needs the signed pressure evaluated at this fixed mass. In the original orientation, with $\mathbb E_{\rm g}$ the pure expectation, it gives
$$
 \log\mathbb E_{\rm g} F_j
 \ge \log\operatorname{Pf}(CD_m(I))-C_m(V\beta^{-1/15}+V/N+j).
$$
Indeed $F_j\ge8^{-j}|\operatorname{Pf}(CD_m(U))|$, and the logarithm of the flat thermal trace differs from the logarithm of the $N$th power of the flat transfer norm by at most $6N^3\log 2$. [Fixed-mass signed pressure](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/fixed_negative_mass_pressure.md)

For $0<s<t<1/2$ expand the tilted marked-face product and use the pure bound $\mathbb E_{\rm g}\exp(t\sum_{p\in S}Y_p)\le(1-2t)^{-3|S|/4}$ for every subset $S$. The logarithmic pure cost is bounded by $6V(1-2t)^{-3/4}\exp[-(t-s)\beta\epsilon^2/8]$. On the high-energy event pay for the tilt with $s\beta E_{\rm W}$, retain $(1-s)\beta/2$ in the pure integral, and extract $\exp[-(1-s)V\sqrt\beta/2]$. The pure stiffness-ratio cost and the crude bound on $F_j$ both have logarithm $O(V)$. Since the enlarged volume per marked face is bounded, Jensen's inequality gives
$$
 \frac{\mathbb E_j\operatorname{rank}E}{V}
 \le\frac{\mathbb E_j\operatorname{rank}P}{V}
 \le C_{m,K}\left(\beta^{-16/15}+\frac{j}{\beta V}+\frac1{\beta N}\right).
$$
The expectation concerns the full comass, including $j=0$ for the absolute Pfaffian. [Pure all-subset transform](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/arbitrary_sea_rough_low_modes.md)

### Spacetime clover and a shrinking inverse cutoff

For an original volume-normalized Fourier clover $\Phi_p$, its site norm is bounded by $C/\sqrt V$, uniformly in momentum $p$. The $R$-neighborhood of the marked sites contains at most $C(1+R)^4\operatorname{rank}P$ sites. Apply the projection norm above to the exterior part of $\Phi_p$, take $R$ a sufficiently large constant times $\log\beta$, and recall $g^2=4/\beta$. For the left or right low projection one obtains
$$
 \mathbb E_j\sup_p \frac{\|E\Phi_p\|^2}{g^2}
 \le C_{m,K}(1+\log\beta)^4
       \left(\beta^{-1/15}+\frac{j}{V}+\frac1N\right).
$$
At fixed $j$ and $0<r<1/15$, discard the terms with Dirac singular value smaller than $\beta^{-r}$ in the inverse. Compare this truncated inverse with a bounded continuous inverse multiplier which equals the exact inverse for singular values above $a/2$. The two operators differ entirely between the left and right low subspaces. Their norm difference is at most $\beta^r+C_m$. Cauchy–Schwarz applied to the two preceding bounds yields a vanishing mean supremum for their difference between divided Fourier clovers.

For the bounded multiplier, choose its singular response $s h(s^2)$ with $h$ continuous on $[0,64]$ and $h(u)=1/u$ for $u\ge a^2/4$. Uniform polynomial approximation of $h$ leaves error bounded by $8\|h-h_{\rm poly}\|_\infty\mathbb E_j\|\Phi_p\|^2/g^2$. This expectation is uniformly bounded by the pure all-subset tilt transferred through the preceding pressure comparison. Every fixed polynomial gives finitely many translated clover pairs with bounded-range parallel transport. The pure rooted Maxwell test has probability at most $e^{-cV}$ for a fixed deviation of any bounded Lipschitz empirical test. Its upper transfer cost here is $e^{o(V)}$. The same transferred tilt, applied to $\sum_p Y_p\mathbf1_{Y_p>T}$, bounds its expectation divided by $V$ by $C e^{-cT}+o(1)$ at each fixed $T$. Since each divided squared clover is bounded by a fixed sum of neighboring $Y_p$, this permits truncation of the quadratic tests. The finitely many displacement phases have modulus one, so coefficient convergence in mean gives convergence in mean of the momentum supremum. The thermal momentum grid has the exact seam phase. If the phase is evaluated at an arbitrary real momentum in a fixed fundamental cell, polynomial walks crossing the coordinate seam involve $O(1/N)$ of the origins at fixed degree; translation invariance and the mean divided clover square suffice there. The flat gap restores the full fixed-mass free Wilson–Maxwell response in the polynomial limit. [Pure rooted-test concentration](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/funded_ward_cube_rate.md)

The uncut inverse weights singular amplitudes arbitrarily close to zero. The defect count and clover projection estimates leave this inverse moment, the fixed-field Pfaffian orientation, and the signed Ward margin at physical separation open.

Signed by OpenAI Codex, independent scientific reviewer for Li Botao, November 30, 2026.
