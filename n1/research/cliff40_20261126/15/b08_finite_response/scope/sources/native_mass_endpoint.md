# Removing the gluino mass for every fixed finite set of insertions

Use the original fundamental-admissible $SU(2)$ gauge integral on the periodic four-torus. Let $N$ be the number of sites per axis, $V=N^4$, $a=\ell/N$ the physical spacing, and $g^2=K/\log N$ with $K>0$ fixed. Consider $2k$ ordered smeared gluino fields for fixed $k$, possibly with link-dependent gauge-covariant tests. In cell units put their complex-linear row functionals in $F$. Assume that their $L^2$ operator norms are bounded by a fixed power of $N$ uniformly on the admissible links and that the resulting coefficient paired with the gauge observable is gauge invariant. A polynomial number of such terms, with polynomially bounded prefactors and common bounds, is allowed. For physical $L^2$ spinor tests use the unitary cell identification and the factor $a^k$ for $k$ physical covariances. The conclusion includes smeared site bilinears and the separated supercurrent tests already used in this project. [Continuum and site sources](fermion_refinement.md) · [Physical supercurrent tests](supercurrent_source_integrals.md#5-an-absolute-mass-removal-bound-for-the-original-signed-measure)

Denote the normalized insertion with an additional bounded measurable gauge observable $O$ by $\langle O\,(F\lambda)_1\cdots(F\lambda)_{2k}\rangle_{g,m}$, with one field for each row of $F$ in order and scalar gluino mass $m$ in cell units. At $m=0$ use the zero-mode-saturated unnormalized numerator divided by the original source-free partition function. Then, on all charge sectors together and for $0<m\le1$,

$$
\sup_{|O|\le1}\left|
 \langle O\,(F\lambda)_1\cdots(F\lambda)_{2k}\rangle_{g,m}
 -\langle O\,(F\lambda)_1\cdots(F\lambda)_{2k}\rangle_{g,0}\right|
 \le m\,e^{C_{K,F} V} .
$$

If the insertion is invariant under $\lambda\mapsto\mathrm i\gamma_5\lambda$, the bound improves to $m^2 e^{C_{K,F} V}$. Along $m=N^{-V}$ the errors are at most $N^{-V/2}$ and $N^{-V}$ respectively for large $N$. This is one mass trajectory for every fixed finite list. The cutoff after which the estimate holds can depend on the list. The comparison preserves the physical normalization of the insertion, including where the massless source-free density vanishes.

## 1. A bordered site integral for arbitrary continuum tests

In cell units write $B$ for the real spin-independent covariant average, $P=B^\dagger B$, $L=\not D+2P$, $G_m=(L+m)^{-1}$ and $D_m=2-4B G_m B^\dagger$. The Euclidean charge-conjugation matrices on the fine and site spinors are both denoted by $C$, acting on the corresponding spin space. Transpose in a real color frame is bilinear transpose with respect to the continuum integration and the finite site sum. Thus $B^T=B^\dagger$ and $B$ intertwines the two spin actions of $C$. For positive real $m$ the exact unnormalized coefficient is

$$
 \frac{\mathcal W(L+m)}{\operatorname{Pf}(2C)}
 \operatorname{Pf}\begin{pmatrix}
  C D_m & 2C B G_m C^{-1}F^T\\
  -2F G_m B^\dagger & F G_m C^{-1}F^T
 \end{pmatrix} .
$$

Here $\operatorname{Pf}$ denotes the Pfaffian and $\mathcal W$ uses the original massive cell heat subtraction. The transposes match since $G_m^T=C G_m C^{-1}$ and $C^T=-C$. Eliminating the invertible site block by a determinant-one triangular congruence gives lower block

$$
 F\left(G_m+4G_m B^\dagger D_m^{-1}B G_m\right)C^{-1}F^T
 =F(\not D+m)^{-1}C^{-1}F^T .
$$

Its Pfaffian is the ordered Wick coefficient, and the remaining upper Pfaffian times the prefactor is the original weight. This proves the formula with the project's fixed positive-mass orientation. At zero it gives the mass-lift definition of Witten's saturated coefficient, since the displayed bordered matrix uses only $G_m$. In particular its minors can survive even if $\operatorname{Pf}(CD_0)=0$. [Finite-rank Majorana identity, §3](fermion_refinement.md) · [Witten, §2.3](https://arxiv.org/html/2611.05051v1#S2.SS3)

## 2. One complex mass disk independent of the spacing

The inverse bound on $L$ gives a fixed disk about zero in which $G_m$ is holomorphic and uniformly bounded in operator norm. The site matrix and the bordered Pfaffian are holomorphic there. In expanding along its $2k$ extra rows there are at most polynomially many choices in $V$ for fixed $k$. Each term multiplies at most $2k$ polynomially bounded source entries by a Pfaffian minor of the bounded site matrix. Squaring the minor gives a determinant with modulus at most $C^{12V}$. Thus the normalized bordered Pfaffian has modulus at most $e^{C_FV}$ on a smaller fixed closed disk, independently of the link field.

For the scalar prefactor continue the real squared operator as $K_L(m)=L^\dagger L+4mP+m^2$ in cell units. This polynomial agrees with $(L+m)^\dagger(L+m)$ for real $m$. The base $L^\dagger L$ has a volume-independent gap, so the disk can be chosen with $\operatorname{Re}K_L(m)\ge d\mathbf1$ for fixed $d>0$ in the quadratic-form sense. Its semigroup then has norm at most $e^{-dt}$. The difference from $\not D^\dagger\not D+m^2$ is smoothing of trace norm at most $CV$, because $L^\dagger L-\not D^\dagger\not D$ and $P$ have that bound. Duhamel gives a trace-norm difference of the two heat operators at most $CV t$ for $0<t\le1$ on the disk. The massive unshifted heat trace is $e^{-m^2t}$ times the massless trace. After subtracting $a_0 t^{-2}-m^2a_0 t^{-1}+a_4+m^4a_0/2$, its remainder is bounded by $CVt$ there by scalar Taylor expansion and the original heat estimate. Here $a_0,a_4$ are the cell heat coefficients. The same bound follows for the lifted remainder. At $t=1$ the lifted heat operator has trace norm at most $CV$ by the Duhamel comparison. For $t\ge1$ use the semigroup bound on the remaining time to get $CV e^{-d(t-1)}$. The bounded-perturbation heat series is holomorphic at each fixed time in operator norm. Trace holomorphy follows by Duhamel with the trace-class smoothing difference and the explicitly holomorphic unshifted heat operator at positive time. Integration in time of the subtracted traces is then holomorphic by the uniform integrable bounds. Consequently the lifted weight has a holomorphic continuation bounded by $e^{CV}$ on this disk. [Craig's interpolated covariant block](https://arxiv.org/html/2610.09093v1#A1) · [Uniform heat and smoothing estimates, §§2–3](fermion_refinement.md)

The entire coefficient in §1 is therefore holomorphic there and bounded by $e^{C_FV}$. Cauchy's formula on a smaller disk bounds its change from zero by $|m| e^{C'_FV}$. For real $m$ between that smaller radius and one, $K_L(m)\ge L^\dagger L$ and the gapped inverse, the subtracted heat bound and the Pfaffian-minor bound still apply. Enlarging the constant gives the displayed linear upper bound on the whole interval.

## 3. Mass parity, zero modes, and gauge integration

At a fixed field the dimension of the full Dirac kernel is divisible by four. Each chirality has even complex dimension and their difference is $4q$ in the integer charge sector $q$. The positive massive weight thus continues evenly through $m=0$ at this field. In detail, separate the kernel term at heat times above one. For a kernel of complex dimension $j$ its factor is $m^{j/2}$ times a function analytic in $m^2$ near zero on the positive real line. The remaining long heat trace has a positive spectral gap at this field, and the subtracted short-time trace is analytic in $m^2$ there. Since $j/2$ is even, the unique continuation of that positive-mass expression is even. This argument concerns the numerator at a fixed field and does not assume a uniform gap in the physical Dirac operator. [Index and kernel powers](chiral_pair.md) · [Axial transformation law](supercurrent_channels.md#1-the-axial-symmetry-on-the-actual-gluino-integrals)

Away from $m=0$, $(\not D-m)^{-1}=-\gamma_5(\not D+m)^{-1}\gamma_5$ at real masses. Therefore the covariance at negative mass is the covariance at positive mass conjugated by $\mathrm i\gamma_5$ on each of its two spinor slots, with transpose on the second slot. Together with the even massive weight this gives the source coefficient at $-m$ as that at $m$ with $F$ replaced by $F\mathrm i\gamma_5$. On the real intervals near zero this follows by continuing the fixed-field covariance and weight just described. The polynomial border supplies the continuation at zero even where the covariance has poles. For an axially invariant product the odd Taylor coefficients vanish identically. Cauchy's bound in §2 now starts at $m^2$. An axially odd product has vanishing massless coefficient. In a nonzero-index sector a nonvanishing invariant coefficient at zero retains its zero-mode saturation.

For either parity, multiply the pointwise bound by $e^{-S_g/g^2}|O|$ and integrate with fundamental-link Haar probability. The pure-gauge integral divided by the massless partition function is at most $e^{C_K V}$ at the stated logarithmic coupling by the independent-plaquette upper bound and the rooted massless lower bound. The change of the source-free normalization is at most $m^2 e^{C_KV}$ in relative units, and its positive-mass value is bounded below by $e^{-CVm^2}$ times the massless value. These follow also from the squared-mass derivative of the four least modes. The pointwise bound on the full positive-mass coefficient from §2 then bounds its normalized total variation by $e^{C_{K,F}V}$. Differencing the two normalized integrals proves both claims. [Mass and probability normalization, §5](supercurrent_source_integrals.md#5-an-absolute-mass-removal-bound-for-the-original-signed-measure) · [Exact bordered Pfaffians, including saturated kernels](fermion_refinement.py)

The estimate compares the two mass choices at each $N$. Existence and supersymmetry of a common continuum limit require convergence and Ward identities for the resulting full gauge integrals as $N$ varies.
