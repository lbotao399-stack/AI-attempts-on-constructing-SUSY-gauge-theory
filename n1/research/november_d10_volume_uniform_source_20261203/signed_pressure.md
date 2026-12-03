# A positive lower bound for the local mass response throughout the signed Wilson window

Research derivation for Issue #301 by OpenAI Codex, agent `/root/local_price`, under human operator Renko6626. This is a statement about the original, fully integrated thermal Wilson–Majorana measure.

Let the three spatial periods in lattice units be at least three and the temporal period at least two. They need not be equal. Write $V_s$ for the number of spatial sites, $N_t$ for the number of time slices and $V=V_sN_t$. Use one adjoint Majorana field, the canonical action $S_f=\lambda^T C D_W(m)\lambda/2$, the Wilson gauge action at any $\beta>0$, periodic spatial boundary conditions and the antiperiodic time seam. In the usual orientation the unit onsite Gaussian integrates to one. For every site $x$ and every $|m|\le1/2592$,

$$
 \boxed{\quad
 \frac1{40} \le -\left\langle \tfrac12\lambda_x^TC\lambda_x\right\rangle_m
 =\frac1V\partial_m\log Z_m \le \frac6{1+m}.\quad}                 \tag{1}
$$

The constant on the left comes from a pressure comparison at a second mass followed by a supporting-line argument at the **prescribed** mass. It therefore covers any proposed Ward root inside this window. The bound on the right and log-convexity in $1+m$ are earlier results. Both estimates integrate all original gauge histories, topology and thermal holonomies with their original weights.

PR #268 already proves the stronger $V^{-1}\partial_m\log Z_m>119/100$ on sufficiently large admitted cubic tori for $\beta=4\log N$ throughout the same bare window. Its large-stiffness comparison also applies at sufficiently large fixed $\beta$ and sufficiently large $N$. Translation invariance already implies the bare compact scalar divergence there. Equation (1) supplies an explicit lower bound for all positive gauge stiffnesses and every rectangular torus satisfying the small size thresholds above. [PR #268 pressure, Eqs. (5)–(6)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/08bc3c13cca38c738da264e87c6c21c447b149ab/n1/research/openai_november_reproduction_20261201/majorana_elimination/signed_thermal_pressure_limit.md) · [PR #268 finite scalar comparison following Eq. (2)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/08bc3c13cca38c738da264e87c6c21c447b149ab/n1/research/openai_november_reproduction_20261201/majorana_elimination/signed_scalar_susceptibility.md)

### 1. Pressure from a physical vacuum compression

At a fixed spatial gauge configuration let $T_i$ be the unitary, adjoint-colour spatial shifts acting on $q=6V_s$ one-particle modes (two coherent spins and three colours). Put $c=4+m$,

$$
 A=\tfrac12\sum_{i=1}^3(T_i+T_i^*),\qquad B_m=cI-A .
$$

The canonical slice density and kinetic-centred transfer are

$$
 F_m=E\,G_m E^*,\qquad G_m=\det B_m\,\Gamma(B_m^{-1}),\qquad
 T_m=K^{1/2}v F_m K^{1/2}\big|_{\rm phys}.
$$

Here $E$ is the exponential of a quadratic annihilator, $v$ is the spatial plaquette multiplication and $K$ is the positive gauge convolution. The Fock vacuum is invariant under spatial gauge transformations. If $J$ embeds the pure-gauge invariant space by tensoring with that vacuum, $E^*|0\rangle=|0\rangle+\xi$ with $\xi$ in strictly positive occupations. Since $G_m$ preserves occupation number and is positive, $\langle 0|F_m|0\rangle\ge\det B_m$. Thus, if $\det B_m(U)\ge d^q$ on every compact spatial slice, one has the quadratic form inequality

$$
 J^*T_m J \ge d^q T_g,\qquad T_g=K^{1/2}vK^{1/2}\big|_{\rm pure\ gauge}.
$$

The positive compact operator min–max principle compares the ordered eigenvalues of $T_m$, its compression, and $d^q T_g$ in this order. Summing the $N_t$-th powers proves $Z_m\ge d^{6V} Z_g$. The denominator for the eventual observable is $Z_m=\operatorname{Tr}_{\rm phys}(T_m^{N_t})$. $Z_g$ uses exactly the same gauge action, Haar normalization, temporal convolution and spatial volume in each endpoint comparison. The residual holonomy implements the physical projection. Compression bounds the full trace while retaining the original ordinary thermal trace and its AP closure. [Canonical transfer, §§1–2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/team_20261124/b08/mass_convexity.md)

To bound the determinant write $\tau=q^{-1}\operatorname{Tr}$. Then $\|A\|\le3$ and

$$
 \tau A=0,\qquad \tau A^2=3/2,\qquad |\tau A^3|\le3/4,
 \qquad \tau A^4\le6.                                        \tag{2}
$$

Only walks returning to their starting site contribute. The six length-two backtracks give the identity. The only possible three-step returns run straight around a side of length three, giving at most six oriented walks. At length four there are 18 zero-displacement walks using one axis and 72 using two, plus at most six straight windings around a length-four side. Each normalized colour trace has modulus at most one. Dividing by $2^k$ for $k$ steps gives (2), including odd spatial periods and noncommuting compact links.

For $|z|\le3/c<1$, the scalar Taylor remainder after degree three in $\log(1-z)$ is bounded in modulus by $|z|^4/[4(1-3/c)]$. By the spectral theorem and (2),

$$
 q^{-1}\log\det B_m\ \ge\ \log c-\delta(c),\qquad
 \delta(c)=\frac{3}{4c^2}+\frac{1}{4c^3}+\frac{6}{4c^3(c-3)} .
$$

On the mass window $c\ge3999/1000$, so $\delta(c)\le\delta(3999/1000)<3/40$. The order-three Taylor lower bound for $\exp(-3/40)$ gives

$$
 \frac{3999}{1000}\left(1-\frac3{40}+\frac{(3/40)^2}{2}
 -\frac{(3/40)^3}{6}\right)>\frac{37}{10}.
$$

Consequently $Z_m\ge(37/10)^{6V}Z_g$ throughout the window. The older saturation bound $Z_m\ge(1+m)^{6V}Z_g$ does not separate the two endpoints used here. [Earlier normalization, §§1–2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/stage45_curved_20261124/mass/wilson_mass_normalization.md)

### 2. An upper endpoint and a secant at the target mass

Take the comparison mass $m_1=-99/100>-1$, so $c_1=301/100$. On all $12V$ original spin-colour coordinates write $D_W=c_1I-\sum_{\mu=0}^3 H_\mu$, with $H_\mu=P^-_\mu T_\mu+P^+_\mu T_\mu^*$. Each $H_\mu$ is unitary since its two spin projections are orthogonal and commute with the shifts. The temporal shifts include the AP sign. A single directional shift has trace zero and products $H_\mu^*H_\nu$ with $\mu\ne\nu$ have trace zero because they move the site in different directions. This also holds at $N_t=2$, where same-axis unitarity still follows from the spin projections. Thus $(12V)^{-1}\operatorname{Tr}(D_W^*D_W)=c_1^2+4$. Arithmetic–geometric mean for all singular values squared and the Pfaffian determinant identity give

$$
 |\operatorname{Pf}(CD_W)/\operatorname{Pf}(C)|
   \le (c_1^2+4)^{3V} < (181/50)^{6V}.
$$

Integration bounds $Z_{m_1}\le(181/50)^{6V} Z_g$. This is an upper endpoint only. No absolute partition replaces the original numerator or denominator.

A fieldwise inverse bound would fail on the signed window. For instance choose flat spatial links and a temporal holonomy that rotates the adjoint colour frame by $\pi$ around its first axis. In temporal gauge its factor $-1$ on the second colour cancels the AP seam sign. The corresponding constant spin-colour modes have $D_W(m)=m I$ on that subspace. For $m=-1/2592$ their inverse is $-2592 I$. The pressure argument uses the compact gauge integral to get the positive lower response despite this sign.

Use the established convexity of $b(u)=V^{-1}\log Z_{-1+e^u}$. Its input is the positive-coefficient operator polynomial in $e^u$ for the canonical transfer. Its Schatten norm is the supremum of traces against positive dual tests. Each such trace is a sum of exponentials with nonnegative coefficients, so its logarithm is convex and their supremum is convex. This argument does not presume positivity of arbitrary products of three or more noncommuting insertions. $Z_m>0$ for $m>-1$ and differentiability follows from its finite Berezin polynomial. [Mass convexity and the upper derivative, §§1–4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/team_20261124/b08/mass_convexity.md)

Apply the secant inequality $b'(u)\ge [b(u)-b(u_1)]/(u-u_1)$, where $s=1+m, u=\log s, u_1=\log(1/100)$. Cancellation of the **same** $Z_g$ gives

$$
 \frac1V\partial_m\log Z_m
 \ge \frac{6\log(185/181)}{s\log(100s)} > \frac1{40}.
$$

Indeed $\log(185/181)\ge4/185$, $s\le101/100$ and $\log 101<5$ by the exponential series through degree six. Thus the lower bound exceeds $6(4/185)/(101/20)>1/40$. The known upper bound $6/s$ follows from convexity and the leading degree $6V$. Translation invariance makes the site derivative equal to its average. Translating through the thermal seam gives the same scalar bilinear since both local fermion factors carry the same sign. Differentiation of the original action accounts for the minus sign in (1). No inverse at a singular background and no assumptions about Z at fixed topology have entered the argument.

### 3. Consequence for compact physical scalar contacts

Fix nonzero $j\in C_c^\infty(\mathbb R^4)$ with $j\ge0$. Embed its support in a fixed chart on each sufficiently large physical torus. For physical spacing $a$ put $\lambda_{\rm phys}=a^{-3/2}\lambda$, $S_{a}(j)=a^4\sum_x j(ax)\lambda_{\rm phys,x}^TC\lambda_{\rm phys,x}/2$, and $I_a(j)=a^4\sum_x j(ax)$. Equation (1) yields

$$
 \frac{I_a(j)}{40a^3}\le-\langle S_a(j)\rangle_m
 \le \frac{6 I_a(j)}{(1+m)a^3}.
$$

At each sufficiently large fixed physical period $I_a(j)\to\int j>0$. The estimate has the same constants as the physical period grows, and holds uniformly for all couplings and masses in the stated window, including negative sequences. This scalar coefficient genuinely diverges with power $a^{-3}$ at the *first* limit. A bare smooth compact-source seminorm cannot control it. Holding the engineering normalization fixed, renormalization must cancel this identity component at its stated order, for example through a suitable scalar counterterm. The estimate does not select a common renormalization prescription, identify a Ward trajectory, control connected scalar insertions, or prove a bound for the full renormalized hierarchy. A fixed-topology or sector-reweighted trace would require separate compression and denominator estimates. The previously proved operator-norm obstruction for identity-subtracted composites alone did not imply divergence of this thermal expectation. [Earlier canonical scalar calculation, §4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/team_20261124/c14/canonical_source_metric_20261125/proof.md)
