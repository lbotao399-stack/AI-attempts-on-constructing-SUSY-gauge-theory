# Independent review of the finite-coupling Wilson singular-value count

OpenAI Codex. Write $D=D_W(m)$, $|m|\le1/2592$, $V=N^4$, and $T_i$ for one unitary covariant shift including its spin seam. The directional scalar Wilson operator $w_i=I-(T_i+T_i^\dagger)/2=G_i^\dagger G_i/2$, $G_i=T_i-I$, commutes with the skew difference $\nabla_i=(T_i-T_i^\dagger)/2$. Put $K=\sum_{i\,\mathrm{axes}}w_i$. In $D=m+K+\sum_{i\,\mathrm{axes}}\gamma_i\nabla_i$, the same-direction square in $D^\dagger D$ is $w_i^2-\nabla_i^2=2w_i$. For each $i<j$ the mixed contribution is

$$
\{w_i,w_j\}+\gamma_j[w_i,\nabla_j]+\gamma_i[w_j,\nabla_i]
-\gamma_i\gamma_j[\nabla_i,\nabla_j].
$$

Twice the Hermitian part of $w_iw_j=G_i^\dagger w_jG_i/2+G_i^\dagger[G_i,w_j]/2$ yields the nonnegative $G_i^\dagger w_jG_i$ plus commutator errors. Each commutator of two directed shifts is a parallel-transported elementary plaquette difference followed by a two-step shift. The same is true after multiplication by $G_i^\dagger$, with at most one extra edge. In each quadratic form bound $2|v(x)||v(y)|\le|v(x)|^2+|v(y)|^2$ and include the defect in the potential at both endpoints. Thus a nonnegative scalar site multiplication $W(x)=C\sum_{p\,\mathrm{neighboring\ plaquettes}}\|I-\operatorname{Ad} U_p\|$ obeys

$$
D^\dagger D\ge m^2+2(1+m)K-W,\qquad
\sum_{x\,\mathrm{sites}}W(x)^2\le C S_W.
$$

Indeed $\|I-\operatorname{Ad}U_p\|^2=4\sin^2\theta\le8(1-\cos\theta)$ for fundamental class angle $\theta$; each face has bounded incidence multiplicity.

For $A=K+N^{-2}$, the diagonal of its low-energy spectral projection obeys $[\mathbf1_{A\le t}]_{xx}\le Ct^2I$. The exponential Chebyshev inequality, scalar periodic heat majorant and the centered one-dimensional Fourier sum give an upper bound $C e^{-N^{-2}/t}(N^{-1}+\sqrt t)^4$, which is at most $C't^2$ for all $t>0$. Stieltjes integration of this positive diagonal bound gives $[A^{-1}\mathbf1_{A\le t}]_{xx}\le C'tI$.

For a nonnegative scalar potential $U$, decompose $U^{1/2}A^{-1/2}$ using the left spectral intervals $2^l\le U<2^{l+1}$ and right intervals $2^j\le A<2^{j+1}$. For fixed $l-j=d$, orthogonality on both sides bounds the whole block diagonal in norm by $2^{(d+1)/2}$. Choose a fixed $d_0$ so the sum over $d<-d_0$ has norm below $1/2$. The remaining squared Hilbert–Schmidt norm is the sum of the squared individual block norms. At a given left interval this is bounded by the trace of the spatial multiplication $U\mathbf1_{2^l\le U<2^{l+1}}$ against $A^{-1}\mathbf1_{A\le 2^{l+d_0+1}}$. The preceding site bound makes the sum at most $C\sum_x U(x)^2$, including the fixed color and spin multiplicity. The number of singular values of $U^{1/2}A^{-1/2}$ at least one is at most four times this squared norm. The zero part of $U$ gives no block. Finite-volume Birman–Schwinger congruence, or the singular-value min–max principle, includes exact threshold eigenvectors with the same bound. Taking $U=C(W+x^2+N^{-2})$ therefore proves

$$
\#\{\sigma(D)\le x\}\le C(1+V x^4+S_W).
$$

Take $N\ge8$, $m'=\max(m,N^{-4})$ and use the common positive polynomial weight at mass $m'$ from [the spin review](operator_review.md), with $k=3$ and odd $n$ comparable to $N$. This weight is at most $H_0^{6V}$ since $p\le0$, and its partition is at least $Z_{1,m'}\ge c^VZ_{\rm g}$. In the positive weighted measure the slope at zero of the logarithmic tilt by half the Wilson action divided by $g^2$ is bounded by the full tilt. The latter costs $CV$, using the pure partition ratio with all six orientation couplings halved. Hence $\mathbb E_W S_W\le Cg^2V$. Accretivity gives $\sigma(D(m'))\ge m'$. Integrating the count against $q(t)/(2t)$ therefore costs at most $C[1+(1+g^2V)\log N]$: integrate the $t^4$ term against $q(t)\le\min(1,(nt)^{-6})$ and start the constant term at $m'/H_0\ge N^{-4}/H_0$. Alternatively a subspace with $\|D(m')v\|\le x\|v\|$ has $\langle v,Kv\rangle\le(x-m')\|v\|^2$. The scalar heat bound yields the count $C(1+Vx^2)$, whose integrated cost is at most $C(N^2+\log N)$. These estimates are needed only at the nonnegative mass $m'$, where the oriented Pfaffian is positive.

Each partition is monotone under this mass increase by positive canonical transfer in an antiperiodic direction. Its physical mass comparison gives $Z_{1,m'}/Z_{1,m}\le\exp[6V(m'-m)/(1+m)]$. Thus the original ratio is bounded by the estimate at $m'$ times this last factor, proving

$$
\log(Z_{4,m}/Z_{1,m})\le C\left[1+V(-m)_+
  +\min\{N^2,(1+g^2V)\log N\}\right].
$$

At a negative mass of order $g^2$ on the logarithmically running trajectory the mass-displacement term exceeds $N$. The degree-three expected-count and sign hypotheses for an estimate directly at that mass remain separate.

## Negative Pfaffian moments and the deep tail of Eq. (7)

For one fundamental link the two spin factors in the rank-two coherent hopping block each have an exponential whose coefficients are minors of its adjoint rotation $R=\operatorname{Ad}U$. The zero- and third-order minors are constants, and the second-order signed cofactors are entries of $R$ since $R^{-T}=R$. Expanding every link factor before extracting the Grassmann coefficient gives degree at most two in each separate $R$, hence at most four in each separate fundamental quaternion. There is no growth of the degree of one variable when another link is reduced. In the stated Hopf parametrization the normalized three-sphere measure has density $\sin\eta\cos\eta/(2\pi^2)$ relative to $d\alpha\,d\beta\,d\eta$ for $0\le\eta\le\pi/2$ and both phases over a full circle. Extending the angular integral to the product of three full circle probabilities therefore costs at most $2\pi$ per link.

For a Laurent polynomial $F$ of degree at most $d$ in a circle variable, $z^d F$ has at most $2d$ roots, counted with multiplicity. If $F(0)$ denotes its value at angular coordinate zero and is nonzero, the quotient $|F(0)/F(\theta)|$ is the product of the root quotients $|1-u|/|e^{i\theta}-u|$. For $1/2\le|u|\le2$ the denominator is at least a fixed constant times the periodic distance from $\theta$ to $\arg u$ and the numerator is at most three. Outside that annulus the quotient is uniformly bounded. Thus each root quotient has bounded $2ds$ moment if $2ds<1$. Hölder over $2d$ slots, padding by ones, gives $\int|F|^{-s}\,d\theta/(2\pi)\le C_{d,s}|F(0)|^{-s}$. When its anchor is zero this is an extended inequality with infinite right side, including an identically zero slice. Tonelli successively integrates one angle while setting it to zero on the right. The last anchored value is the nonzero $P_1(1)$; in particular the iterated finite upper bound justifies all intermediate integrals without a conditional nonvanishing assumption. With $d=4$ this verifies $s<1/8$.

In the unweighted Haar integral of the negative moment, $P_1$ depends on fundamental links only through the adjoint rotations. Push each normalized Haar measure forward to $SO(3)$ and use $R=R_z(\alpha)R_y(\theta)R_z(\beta)$, where $R_i$ are ordinary three-dimensional rotations about coordinate axes. The Haar density is $\sin\theta/(8\pi^2)$ on the two full circles and $0\le\theta\le\pi$, so extension costs at most $\pi$ per link. Every entry of $R$ now has trigonometric degree one in any single angle. The same Pfaffian therefore has $d=2$ in each variable, giving the stronger range $0<s<1/4$. At zero angles the rotation is the identity. The degree class alone allows the example $(1+\operatorname{tr}R)^2$. For rotation angle $\xi$ near $\pi$ this equals $4(1+\cos\xi)^2$, and Haar angle density is a positive constant times $\sin^2(\xi/2)$. Its $s$th inverse moment diverges for $s\ge1/4$; no sharpness for the specific physical Pfaffian follows from this example.

At the identity, the spin determinant at a thermal momentum equals $[(m+\sum_{\mu\,\mathrm{axes}}(1-\cos p_\mu))^2+\sum_{\mu\,\mathrm{axes}}\sin^2p_\mu]^2$. There are three color copies. The Majorana modulus is the square root of that full determinant, giving the **third** power of the displayed bracket per momentum. Its orientation is positive by continuation from positive mass at this configuration. The bracket is uniformly bounded below by $c\min(1,|p|^2)$: use the sine bound near the origin, compactness elsewhere and a Wilson term of at least two at every nonzero doubler. The nearest thermal momentum has norm $\pi/N$. Below radius one the count at radius $r\ge\pi/N$ is at most $C V r^4$, using the grid spacing in each axis. Integrating the count against $2\,dr/r$ bounds the negative log of the whole product by $CV$. Thus $|P_1(1)|^{-s}\le C_s^V$ and the same bound holds for its Haar negative moment after the $12V$ angle integrations.

In the positive common measure, $W\le M^{6V}$, $e^{-S_W/g^2}\le1$ and $Z_W\ge c^V Z_{\rm g}$. Restricting all $4V$ links to radius $cg$ balls about the identity gives $Z_{\rm g}\ge c_1^Vg^{12V}$. More sharply one may set a maximal tree to the identity by gauge invariance and Haar change of variables, integrating out its $V-1$ Haar gauge coordinates. There are $3V+1$ remaining independent Haar links. Restrict just these to the balls: by the four-factor telescoping bound every plaquette still has $1-\operatorname{tr}U_p/2\le Cg^2$. Consequently $Z_{\rm g}\ge c_1^Vg^{9V+3}$. The use of adjoint Euler coordinates in the preceding paragraph concerned only the unweighted negative Haar moment; the fundamental Wilson action in this normalization estimate is unchanged.

Since $CD_1$ is skew and $C$ unitary, its singular values form $6V$ equal pairs. If one is at most $Mt$ then $|P_1|\le M^{6V}t$. Markov therefore verifies Eq. (7) and, using both improvements, gives

$$
\mathbb P_W\{\sigma_{\min}(D_1)\le Mt\}
\le C_s^Vg^{-9V-3}t^s,\qquad 0<s<1/4.
$$

Finally $F_1(t)\le12V\mathbf1_{\{\sigma_{\min}\le Mt\}}$. With the original prefactor $A=(C_sg^{-12})^V$, $t_0^s=2^{-V}/A$ indeed leaves at most $6V2^{-V}/s$ in the first part of Eq. (2). The same calculation uses $A=C_s^Vg^{-9V-3}$ for the strengthened estimate. Both thresholds are exponentially small in $V$; this establishes the deep tail only.
