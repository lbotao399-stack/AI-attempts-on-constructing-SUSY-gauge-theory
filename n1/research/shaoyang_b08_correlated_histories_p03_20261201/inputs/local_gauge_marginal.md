# A local positive gauge action for the full Wilson marginal on a bare-mass interval

Use the physical thermal Wilson action $S_W/g^2$ with normalized fundamental Haar measure, one adjoint Majorana field, spatially periodic and temporally antiperiodic spinors. The square torus has $N^4$ sites. The Wilson operator in hopping normalization converted to the canonical mass is $D_W(m)$; $m$ is dimensionless. Write $H=\gamma_5D_W(m)$, $K=\operatorname{Re}D_W(0)$ and $V=N^4$. Let $d$ bound the degree in each link's quaternion entries of the oriented vacuum Pfaffian and of any complete unnormalized source minors under consideration. Choose the explicit $c_d>0$ in the preceding local cube estimate. Our result uses
$$
g^2=K_0/\log N,\qquad u=c_dg^2,\qquad -u/2\le m\le1/2592,\qquad K_0>0 .
$$
For all sufficiently large $N$ this lies in $|m|\le1/2592$. There is a positive compact gauge-only probability with finite-range action whose difference from the full normalized, possibly signed, Wilson gauge marginal is bounded in variation norm by $C\exp[-c(\log N)^2]$. Its physical interaction range tends to zero at fixed physical side. Complete fixed-order physical Wick insertions with polynomially bounded rows have local polynomial representatives in the same law with the same type of error. With the vacuum degree alone the same construction bounds the entire odd thermal parity probability by $C e^{-c(\log N)^2}$. Every bounded odd physical operator obeys the separated estimate of §5. [Bare-mass window and constants](../wilson_bare_coupling_window/README.md) · [Source domain](../wilson_low_band/README.md) · [Wilson normalization](../stage30_20261124/wilson/axial_mass/thermal_mass_endpoint.md)

## 1. A local event forcing a gap

Set $R=\lceil u^{-1/2}\rceil$. At every translated box of side $2R$ vertices use its tiling by $R^4$ vertex-disjoint cubes of side two, starting at the box's lower corner. A cube is rare when the least eigenvalue of the internal free-boundary covariant form of $K$ is at most $14u$. Count a box as violating if at least $R^4/1016064$ of its cubes are rare. Let $G$ mean that there are no violating boxes. This is a product of local gauge-invariant indicator constraints. A spin seam in a lifted cube is an exact vertex-sign change. Translation, reflection and permutation of coordinates preserve the set of box tilings upon relabeling their lower corners.

For $2R+2<N$, the localization and conditional occupancy arguments of the cited proof give the two separate implications
$$
U\in G\quad\Longrightarrow\quad\lambda_{\min}(K)>u,\qquad
\Pr_{|J|}(G^c)\le\eta_N=N^4 e^{-u^{-2}} .
$$
Here the probability has weight $|J|e^{-S_W/g^2}$ for any specified nonzero degree-$d$ polynomial of the type above. The second bound is proved for the box-occupancy event itself, by conditioning successively on disjoint internal links and taking the union over box positions. A tail bound solely for $\lambda_{\min}(K)$ would be insufficient. The occupancy estimate is uniform in the coefficients of the single-link polynomials and hence in $m$. On $G$, $\operatorname{Re}D_W(t)>u/2$ for every $t\ge m$ since $K>u$ and $m\ge-u/2$. If $m>0$, the path down to zero also has positive real part on $G$. Thus $|H|>u/2$ and the real vacuum Pfaffian has positive orientation there by continuity from $m=0$. [Localization and conditional occupancy, §§3–4](../wilson_bare_coupling_window/README.md#3-localization-and-occupancy-of-rare-blocks)

## 2. A finite-range action and its normalized error

Use $M=16$ as a uniform upper bound for $\|H\|$. The diagonal has modulus $|4+m|$ and the eight nearest-neighbor terms are products of spin projectors and unitary transports, each of norm at most one. Set $n=\lceil(\log N)^4\rceil$ and $X=1-H^2/M^2$. In the original orientation $|\operatorname{Pf}(C D_W)/\operatorname{Pf}(C)|=\det(H^2)^{1/4}$. Define the approximate Pfaffian by
$$
\log P_n=3V\log M^2-\frac14\sum_{\substack{j=1,\ldots,n\\\mathrm{logarithm\ series}}}\frac{\operatorname{Tr} X^j}{j}.
$$
The color-spin dimension is $12V$. On every field $0\le X\le1$, so $P_n\le M^{6V}$. On $G$, $\|X\|\le1-q$ for $q=u^2/(4M^2)$. The scalar logarithm series gives
$$
0\le\log P_n-\log|\operatorname{Pf}(C D_W)/\operatorname{Pf}(C)|
\le E_N=\frac{3V e^{-q(n+1)}}{(n+1)q}.
$$
This follows by bounding the tail of the scalar logarithm series on the spectrum. Each site diagonal of $X^j$ uses closed Wilson hopping paths of length at most $2j$. For $2n<N$ they have zero winding on the torus. Each site trace and each box constraint is gauge invariant. The compact weight $\mathbf1_G P_n e^{-S_W/g^2}$ uses local terms of lattice diameter at most $\max(4n,8R)$ in the link graph up to a fixed endpoint shift. The factor $P_n$ enters with a minus sign in the effective action.

Let $\mu_{\rm abs}$ be the absolute vacuum probability, $Z_m$ the physically oriented partition function and $Z_{\rm abs}$ the absolute one. The signed normalized gauge marginal has sign density divided by $Z_m/Z_{\rm abs}\ge1-2\eta_N$. Compared with $\mu_{\rm abs}$ conditioned on $G$, its variation norm (the supremum over tests of modulus at most one) is bounded by $2\eta_N/(1-2\eta_N)$: the exterior contribution has absolute mass at most $\eta_N/(1-2\eta_N)$, and the interior normalization difference is at most the same. On $G$ the ratio of approximate to true positive vacuum weights is in $[1,e^{E_N}]$. Normalizing the approximate law there changes the conditional law in variation norm by at most $e^{E_N}-1$. Thus the combined error is at most
$$
\frac{2\eta_N}{1-2\eta_N}+e^{E_N}-1\le C e^{-c(\log N)^2}.
$$
The constants depend on $d,K_0$ and are independent of $m$ in the interval. Indeed $u^{-2}=(\log N)^2/(c_dK_0)^2$ and $q(n+1)\ge(c_d K_0)^2(\log N)^2/(4M^2)$. The factors $N^4$ can be absorbed by decreasing the positive exponent for sufficiently large $N$.

**Finite action on every compact link configuration.** Let $B$ count the violating boxes. In place of the hard factor use $e^{-t_NB}$, with $\beta=4/g^2$, $\varepsilon=1/2592$, and
$$
t_N=12\beta V+6V\log\frac{M}{1-\varepsilon}+u^{-2}.
$$
This is still a sum of local box terms with a volume-dependent coefficient. On $G$ the weights agree. On $G^c$ the new unnormalized integral is bounded by $e^{-t_N}M^{6V}$ since $S_W\ge0$. The unnormalized integral on $G$ is at least $(1-\eta_N)Z_{\rm abs}\ge(1-\eta_N)e^{-12\beta V}(1-\varepsilon)^{6V}$, using the thermal transfer lower bound. Thus the strictly positive law on all links changes the previous variation bound by at most $2e^{-u^{-2}}/(1-\eta_N)$. This finite penalty has a discontinuous, bounded box indicator at each finite cutoff. [Physical partition lower bound, §3](../stage30_20261124/wilson/axial_mass/thermal_mass_endpoint.md)

## 3. The same law for physical source minors

For a fixed even number $2s$ of physical Wilson rows let $J$ denote the complete, unnormalized signed or complex source Pfaffian including those rows. Keep its fixed single-link degree bound and allow a fixed polynomial bound in $N$ for row norms, source coefficients and sums of terms. On $G$ its ratio to the physical vacuum Pfaffian is the full ordinary Wick polynomial in $D_W^{-1}=H^{-1}\gamma_5$ with its prescribed Majorana pairing. This ratio is bounded by the product of the row norms times $(2s-1)!!(2/u)^s$ for one antisymmetrized pairing matrix. Sums, fixed spinor matrices and any specified local contact terms carry their own coefficients. Thus the ratio is bounded by a polynomial in $N$ for the fixed source. For an additional bounded measurable gauge spectator apply this absolute bound and the estimates below before multiplying by its supremum norm.

If $I=\int |J|e^{-S_W/g^2}\,dU>0$, the bound under the absolute **source** law in §1 gives $I_{G^c}\le\eta_N I_G/(1-\eta_N)$. On $G$ the Wick bound controls $I_G/Z_{\rm abs}$. Consequently the normalized absolute bad-source contribution is at most a polynomial in $N$ times $\eta_N/[(1-2\eta_N)(1-\eta_N)]$. This remains true for minors with saturation at kernel backgrounds. It uses no inverse estimate there. For $I=0$ the unnormalized source vanishes almost everywhere and its Wick image on $G$ is zero.

Use the finite-range Hermitian inverse polynomial
$$
\frac{H}{M^2}\sum_{\substack{j=0,\ldots,n-1\\\mathrm{geometric\ series}}}X^j .
$$
On $G$ it differs from $H^{-1}$ by $H^{-1}X^n$ in norm at most $(2/u)e^{-nq}$. On the whole link space its norm is at most $n/M$. It has hopping range $2n-1$. Multiplying on the right by $\gamma_5$ gives the replacement of $D_W^{-1}$. Applying the difference to one paired factor at a time in the fixed Wick polynomial costs a polynomial in $N$ times $e^{-nq}$. The resulting Wick polynomial, bounded polynomially on every field, can now be integrated in the strictly positive gauge law of §2. All exterior contributions and normalization changes are bounded by the preceding estimates. Thus its expectation differs from the original physical source expectation by at most $C_{\rm source}e^{-c_{\rm source}(\log N)^2}$. For any fixed list of insertions choose $d$ once to cover the list and vacuum. Locality of the polynomial inverse here is in addition to the support of the supplied rows.

## 4. Reflection and the continuum question

For an even thermal period, take a bounded gauge-invariant positive-time word in the physical Wilson slice algebra, away from the reflection planes. Its reflection uses the project link reversal and complex conjugation. For $0<\kappa=1/[2(m+4)]<1/6$, the exact physical thermal transfer trace on the covered algebra gives a nonnegative reflected norm (factor the reflected product in the trace as a squared Hilbert–Schmidt norm). All sufficiently large periods in our mass interval have this property. Section 2 bounds the change for the same reflected gauge word by its squared sup norm times $C e^{-c(\log N)^2}$. The conclusion holds for bounded positive-time families and for polynomially growing families with the corresponding reduction of $c$. For original fermionic words §3 compares the complete Wick polynomial of the reflected product; Wick contractions between the two halves are included. [Thermal and reflection source algebra](../stage30_20261124/wilson/axial_mass/thermal_mass_endpoint.md) · [Positive Wilson transfer and gauge projection](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dca73e7869c364b5a1a712f1da1ce65a6974ef6a/n1/research/stage25_20261124/source_transfer_theorem.md#5-physical-thermal-traces-the-temporal-holonomy-and-all-source-insertions)

At fixed physical side $\ell$ the range in physical units is bounded by $C\ell(\log N)^4/N$. The same bound with $\ell_N$ in place of $\ell$ also tends to zero on any simultaneous decompactification with $\ell_N(\log N)^4/N\to0$. Existence and nontriviality of the continuum gauge hierarchy, its spacetime symmetry, and supersymmetric mass tuning require separate proofs. In particular this gauge action contains all of the displayed Wilson-loop terms and box penalties. The theorem gives no identification with the pure Yang–Mills continuum theory.

## 5. Spin structures and the odd thermal sector

Allow either spin sign around each of the four cycles, with the same gauge-link integration and positive-mass Pfaffian orientation. For this vacuum statement a single $d=24$ bounds the link degree for all sixteen choices. The good set $G$ is common to all of them. Each internal two-site cube has a removable spin seam. The implication from a low global energy to a violating box uses only unitary parallel transport. Thus the gap holds for each spin choice on exactly the same $G$. The one-link conditional polynomial and box bounds apply for each absolute vacuum law. To see that its normalization is positive, first use the antiperiodic thermal law to obtain a positive Haar measure of $G$ at large $N$. All sixteen Pfaffians are invertible there, with positive orientation since $D_W(t)$ has positive real part all the way to large positive $t$. The orientation is fixed by dividing by the same field-independent $\operatorname{Pf}(C)$ and by continuation from the leading positive mass power. No sign of a periodic partition function was assumed.

Each site diagonal contributing to $\operatorname{Tr}X^j$ is a sum of closed hopping paths of length at most $2j$. Once $2n<N$, changing any spin sign multiplies every such path by one. Consequently $P_n$ and the unnormalized integral $A=\int_G P_n e^{-S_W/g^2}\,dU$ are identical for all sixteen choices, **before normalization**. At a specified spin choice $\sigma$, the physical vacuum integral over $G$ lies in $[e^{-E_N}A,A]$. It contains at least $1-\eta_N$ of that spin choice's absolute normalization. The absolute exterior integral is at most $\eta_N/(1-\eta_N)$ times its interior. Restoring its signed complement therefore gives
$$
\frac{1-2\eta_N}{1-\eta_N}e^{-E_N}A\le Z_\sigma\le \frac{A}{1-\eta_N}.
$$
In particular each $Z_\sigma>0$ at sufficiently large $N$, and every ratio of two such partitions tends to one with error bounded by $C e^{-c(\log N)^2}$ in this mass interval. The common positive gauge approximation also shows that the sixteen normalized gauge marginals differ by at most this size in variation norm.

Keep the periodic spatial spin structure. With $T$ the exact one-step Wilson transfer on the gauge-invariant Hilbert space, the antiperiodic temporal trace is proportional to $\operatorname{Tr}T^N$, and the periodic temporal trace to $\operatorname{Tr}((-1)^F T^N)$, where $(-1)^F$ is fermion parity. The coherent trace seam is their only distinction. The local field transformation, all canonical mass factors and the temporal gauge projection are identical. The positive trace-class transfer is even. Thus the thermal probability $p_-$ of the odd subspace satisfies
$$
0\le p_-=\tfrac12\left(1-\frac{Z_{\rm periodic}}{Z_{\rm antiperiodic}}\right)
\le\tfrac12\left[1-(1-2\eta_N)e^{-E_N}\right]\le\eta_N+E_N/2.
$$
This comparison of two full partition functions controls odd insertions of arbitrarily high complexity. Let $B$ be any bounded physical time-slice operator anticommuting with fermion parity, let $s$ be an integer with $0<s<N$, and put $p_+=1-p_-$. The positive separated thermal quadratic form obeys
$$
0\le\frac{\operatorname{Tr}(T^{N-s} B^\dagger T^s B)}{\operatorname{Tr}(T^N)}
\le\|B\|^2\left[p_+^{1-s/N}p_-^{s/N}
                  +p_-^{1-s/N}p_+^{s/N}\right].
$$
Indeed the two summands in the trace map from each parity to the opposite parity and back. On each apply the trace Hölder inequality with exponents $N/(N-s)$ and $N/s$ to the transfer powers and the operator-norm bound to both insertions. If $s/N$ and $1-s/N$ exceed a fixed positive number, the result is bounded by $C\|B\|^2 e^{-c'(\log N)^2}$. This uses only the vacuum degree in $c_d$, also for a different $B$ at each period. Polynomial growth of $\|B\|$ is absorbed by reducing $c'$. On correlated growing tori the displayed inequality retains its explicit $s/N$ dependence. It does not give a uniform claim at every fixed physical separation for arbitrary rates of decompactification. No energy splitting between individual states has been inferred from the ratio of traces. [Coherent parity seam, normalization and physical projection, §5](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dca73e7869c364b5a1a712f1da1ce65a6974ef6a/n1/research/stage25_20261124/source_transfer_theorem.md#5-physical-thermal-traces-the-temporal-holonomy-and-all-source-insertions)

For a simultaneous whole-space limit, measure physical lengths in any fixed unit and let $\ell_N$ grow with $N$. At a fixed physical time separation $t>0$, take $s=\lfloor Nt/\ell_N\rfloor$. There is a positive constant $c_1$ such that for sufficiently large $N$ the odd thermal quadratic form is bounded by
$$
2\|B\|^2\exp\left[-c_1 t (\log N)^2/\ell_N\right]
$$
when $\ell_N/(\log N)^2\to0$. It vanishes for uniformly bounded odd operators on these tori. If $\ell_N/\log N\to0$, it also vanishes for $\|B\|\le N^b$ with any fixed $b$. This is a limit at nonzero physical separation and growing spatial volume. Contact observables require separate treatment. For example, if a continuum odd field's nonzero vacuum-created state were obtained by OS reconstruction from a positive-time, polynomially bounded odd slice insertion with fixed macroscopic separation from the reflection plane on the latter family, its squared norm would be zero by the displayed bound. This excludes such a representation of a propagating gluino supercurrent in the stated bare-mass window; the interacting critical mass lies outside the conclusions of this argument.

There is a separate finite-volume implication if the continuum spin-partition ratio is identified. Suppose at fixed physical side the target has a parity-preserving, lower-bounded Hamiltonian on a graded Hilbert space, its Gibbs operator at inverse temperature $\ell$ is trace class, and its normalized parity trace is the limit of the lattice ratio. Then the Gibbs trace on the odd Hilbert subspace is zero. The positive Gibbs operator is injective by functional calculus, so the odd subspace is zero. Every parity-odd supercharge on a parity-invariant common domain then vanishes. The standard supersymmetry anticommutator on that domain forces translations to vanish as well. A nontrivial supersymmetric target satisfying this particular finite-volume matching therefore requires a different bare trajectory. This corollary assumes the trace identification; the bounds on the original compact integrals above are unconditional within their stated interval.

In particular, let $m_N\to0$ be a proposed thermal Wilson trajectory on which a covered odd two-point function has a nonzero limit, at fixed physical side or at fixed nonzero separation under the polynomial-norm decompactification above. Its necessary bare-mass condition, with the **vacuum** constant alone, is
$$
m_N<-\tfrac12 c_{24}g_N^2\quad\text{for every sufficiently large }N .
$$
Otherwise infinitely many cutoffs belong to the proved one-sided interval, where that correlation tends to zero. The integral giving the formal one-loop additive mass satisfies $[g^2]m_{\rm crit}<-9/20$ in the project's convention. Locating a nonperturbative critical trajectory requires more than this necessary inequality and the perturbative coefficient. [Wilson one-loop reproduction](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/64) · [Taniguchi, Eqs. IV.16–IV.18](https://arxiv.org/abs/hep-lat/9906026)
