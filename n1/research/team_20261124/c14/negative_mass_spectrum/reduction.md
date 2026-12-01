# A positive comparison transfer at negative Wilson mass

The physical mass is $m=-t$, $0\le t\le1/2592$. We use the original $N^4$ unfluxed Wilson–Majorana torus, $N\ge3$, with periodic spatial spin and antiperiodic time, real adjoint $SU(2)$ links, and positive gauge coupling. The gauge action, thermal trace, canonical coherent overlap and Pfaffian orientation are those of the [signed transfer calculation, (1)–(6)](../../../stage35_followup_20261124/sources/signed_mass_transfer_boundary.md) and the [physical mass normalization, (1)–(8)](../../../stage45_curved_20261124/mass/wilson_mass_normalization.md). The input revision is 8a3955f7e378c1e7779e4e9123f4a83a8ce63e84. We construct a spatially nonlocal auxiliary comparison operator on individual time slices. The final denominator is the original physical partition at $-t$.

## Pointwise comparison

Write $V=N^4$, $\mu=128/V$, $u=t+\mu$, $K=W_{\rm tm}+W_{\rm sp}$, where the two terms are the temporal and spatial parts of the full positive Wilson difference form. On each *individual* time slice form the spectral projection and mass shift
$$
 P=\mathbf1_{[0,1024u)}(W_{\rm sp}),\qquad B=2uP.
$$
Use the direct sum of these operators over time and their identity extension in spin. The spatial operator is real symmetric on site and adjoint color variables, so $B$ is real symmetric, commutes with charge and spin matrices, and transforms covariantly under all time-dependent site gauge rotations. The spectral projection is Borel measurable including eigenvalue crossings. Only bounded measurable coefficients are needed by the finite-volume transfer integral.

Put $D_*=D_W(-t)+B$, $H_*=\operatorname{Re} D_*=K-t+B$, and $a=1023/1024$. Then
$$
 H_*\ \succeq\ aK+\mu I,\qquad B\preceq 2H_* . \tag{1}
$$
Indeed, below threshold $W_{\rm sp}-t+2u\ge W_{\rm sp}+\mu$ and $W_{\rm sp}-t+u=W_{\rm sp}+\mu\ge0$. Above threshold $W_{\rm sp}/1024\ge u$, hence $W_{\rm sp}-t\ge aW_{\rm sp}+\mu$. In both inequalities add the positive temporal form after the spatial comparison. No commutation between spatial slices and the temporal shift is required.

As a result $D_*$ is invertible on each background. Its normalized Majorana Pfaffian $p_*=\operatorname{Pf}(C D_*)/\operatorname{Pf}(C)$ is positive: the straight homotopy from the identity is strictly accretive, retains charge antisymmetry and $\gamma_5$-Hermiticity, and starts with normalized Pfaffian one. The determinant remains positive real along it (conjugate pairs and positive real eigenvalues); the nonzero continuous square root retains the stated sign. With $G_*=D_*^{-1}$, set
$$
 J=I-B^{1/2}G_*B^{1/2}.
$$
The identity $G_*+G_*^\dagger=2G_*^\dagger H_*G_*$ and (1) give
$$
 I-J^\dagger J=B^{1/2}G_*^\dagger(2H_*-B)G_*B^{1/2}\succeq0 .
$$
By the determinant identity for products, $\det J=\det D_W(-t)/\det D_*$. Consequently the **absolute** original vacuum Pfaffian satisfies $|p_{-t}|\le p_*$, including its zeros. $J$ is the identity outside the spatially low modes. The source estimate in the [main proof](README.md) keeps the corresponding saturated minors.

## Cost on the physical thermal trace

On one spatial slice there are $6N^3$ canonical complex one-particle modes. Denote the physical one-particle matrix by $b=1-t+W_{\rm sp}$, now with its two-component canonical spin multiplicity. In the coherent transfer, a time-local spin-scalar real symmetric mass kernel inserts its full spatial quadratic form into $\bar\psi b\psi$. It shifts $b$ to $b+B$, leaving the pair terms $A_{\rm can}$ and both inter-slice overlaps exactly as in the cited coherent representation. One can check this for each spatial matrix element by applying the real orthogonal change of spatial site/color coordinates which diagonalizes $B$ identically in the two spin components, then undoing the change in the slice kernel. These coordinates are used only within the slice multiplication symbol. No time-dependent basis change is made in the kinetic transfer. Thus the auxiliary spacetime Pfaffian integral has the same positive transfer formula with the replacement $b\mapsto b+B$. The spatial Wilson gauge multiplier and the gauge convolution stay identical for the two traces.

Explicitly the two Fock multiplication matrices have their respective middle factors $\det(b)\Gamma(b^{-1})$ and $\det(b+B)\Gamma((b+B)^{-1})$ conjugated by the same invertible pairing factors as in (2) of the signed transfer calculation. Since $P$ is a spectral projection of $W_{\rm sp}$, simultaneous diagonalization shows that the ratio of the two middle factors in an occupation sector is the product over its **unoccupied** low modes of $1+2u/b_i$. All other factors in this ratio are one. Write $r$ for any background-independent upper bound on the rank of the canonical slice $P$. Then pointwise in every slice background
$$
  F_{-t}\ \preceq\ F_*\ \preceq\ cF_{-t},\qquad
  c=\left(1+\frac{2u}{1-t}\right)^r. \tag{2}
$$
The common positive kinetic sandwich and spatial gauge multiplier preserve the order on the full physical gauge-invariant Hilbert space. Its two positive compact operators therefore have ordered eigenvalues $\lambda_j(T_{-t})\le\lambda_j(T_*)\le c\,\lambda_j(T_{-t})$ by min–max. Taking powers of the **scalar eigenvalues** and summing proves $Z_{-t}\le Z_*\le c^N Z_{-t}$. The partition $Z_*$ is the same partition appearing in the positive pointwise bound, including its original coherent normalization. In particular if $Z_{\rm abs}(-t)$ integrates the absolute original vacuum Pfaffian, then
$$
 1\ \le\ \frac{Z_{\rm abs}(-t)}{Z_{-t}}\ \le\
 \frac{Z_*}{Z_{-t}}\ \le\ \exp\!\left(\frac{2Nu}{1-t}\,r\right). \tag{3}
$$

For an explicit rank bound take heat time $1/(1024u)$. The low spectral count is at most $e$ times the heat trace. Each unitary path contributes its length-dependent scalar weight to the absolutely convergent nearest-neighbor heat expansion. Bounding each ordered color transport by one gives the standard periodic scalar heat trace times the six canonical spin/color entries. In centered momentum representatives $n$, the scalar eigenvalue is $2\sum_{i=1}^3\sin^2(\pi n_i/N)\ge8|n|^2/N^2$. The Gaussian sum on $\mathbb Z$ satisfies $\sum_n e^{-d n^2}\le1+\sqrt{\pi/d}$. Hence we may use
$$
 r=6e\left(1+N\sqrt{128\pi u}\right)^3 . \tag{4}
$$
Combining (3)–(4) with $(1+x)^3\le4(1+x^3)$ gives the explicit exponent
$$
 \log(Z_*/Z_{-t})\le
 \frac{48e}{1-t}\left[Nu+(128\pi)^{3/2}Vu^{5/2}\right]. \tag{5}
$$
In particular it is bounded uniformly in $N$ when $t\le A N^{-8/5}$ with fixed $A$. This gives a wider signed-mass window than the previous inverse-four-volume estimate. Real positivity of the physical gauge marginal at negative mass is unnecessary.

## Limitation of the slice comparison

The rank power in this particular use of (2) is visible already on the free spatial configuration. For $0<u\le1$ take modes with $|n_i|\le\lfloor N\sqrt{u}/(2\pi)\rfloor$. These are distinct torus representatives. Their spatial eigenvalues are at most $3u/2$ by $\sin^2 x\le x^2$, so every such canonical mode is in $P$ and $b_i\le1+3u/2$. The empty occupation vector of the two middle factors realizes the product over **all** low modes. Common pairing congruence preserves the least comparison constant. Thus, if $c_{\rm best}$ is the least constant valid in the pointwise Fock upper bound on all spatial link backgrounds, then
$$
 c_{\rm best}\ \ge\
 \left(1+\frac{2u}{1+3u/2}\right)^{6(2\lfloor N\sqrt u/(2\pi)\rfloor+1)^3}.
$$
For $N\sqrt u\to\infty$, repeating this worst-case price on all slices costs at least $\exp(c'Vu^{5/2})$ for an absolute $c'>0$. This lower bound concerns a proof that takes the worst occupation and background at every slice. It supplies no lower bound on $Z_{\rm abs}(-t)/Z_{-t}$ itself. The interacting critical trajectory and the physical-resolution source dictionary still require separate estimates.

## Curvature factors for the same signed source hierarchy

Take $\beta=4/g^2$ and set $s_p=1-\operatorname{tr}_{\mathbf 2}U_p/2$. Denote the positive probability with weight $p_*$ and the original Wilson gauge action by $\nu_*$. It is invariant under lattice translations: the spatial mass kernel on each translated slice is obtained by spectral calculus of the translated spatial Wilson form, and moving the thermal seam is a spinor change of variables. Temporal and spatial directions need not be interchangeable in $\nu_*$.

For a fixed plaquette orientation there are $V$ translates. Tilt the gauge Boltzmann weight by $\exp[(\beta/2)\sum_{p\parallel\mu\nu}s_p]$. Pointwise $p_*(U)\le (8+2u)^{6V}$ since $\|D_W(-t)\|\le8$ and $\|B\|\le2u$. In the untilted denominator (3) and the original [thermal normalization, (7)](../../../stage45_curved_20261124/mass/wilson_mass_normalization.md) give $Z_*\ge Z_{-t}\ge(1-t)^{6V} Z_{\rm gauge}$. The tilted-to-untilted **pure-gauge** partition ratio is at most $2^{3V/2}$ by the [one-plane pressure comparison used in (17)–(18)](../../../stage41_physical_20261125/sources/complete_canonical_curvature_bound.md). Only this pure-gauge estimate uses rotation of the chosen plane. Jensen's inequality and translation invariance now give, for every elementary plaquette in each of the six planes,
$$
 \mathbb E_* s_p\le D/\beta,\qquad
 D=12\log\!\left(\frac{8+2u}{1-t}\right)+3\log 2. \tag{6}
$$

Write $U_p=q_{p,0}I+2q_p^a T_a$ with $T_a=-i\sigma_a/2$. Then $|q_p|^2=1-q_{p,0}^2\le2s_p$ and $\|I-\operatorname{Ad}U_p\|^2=4|q_p|^2\le8s_p$. The original clover is $F_{\mu\nu}(x)=\frac12\sum_{p\ {\rm in\ four\ leaves}}q_p$, with the correct orientations and basepoint transports. Each transport preserves the Euclidean color norm. Cauchy–Schwarz on the four leaves gives $|F_{\mu\nu}(x)|^2\le\sum_p|q_p|^2\le2\sum_p s_p$. Thus for either the adjoint plaquette defect or the clover norm, denoted by $X$,
$$
 (\mathbb E_*X^2)^{1/2}\le g\sqrt{2D},\qquad
 \mathbb E_*(XY)\le2Dg^2 . \tag{7}
$$
Here $Y$ can be either type at any position and orientation, including the same one as $X$. For the pointwise canonical source comparison of the [main proof](README.md), multiply the original insertion by one or two such factors before integration. Pull out the full weighted supremum norm of the remaining polynomial, then apply (7) under $\nu_*$ and (3) to its normalizer. This preserves the additional factors $g\sqrt{2D}$ or $2Dg^2$, respectively, with the same overhead $Z_*/Z_{-t}$. The argument also applies to bounded component contractions with their actual tensor norm. It concerns these explicitly inserted curvature factors; independent bare source contacts still carry their own coefficients. The constant $D$ is uniformly bounded on the stated window for $N\ge3$.
