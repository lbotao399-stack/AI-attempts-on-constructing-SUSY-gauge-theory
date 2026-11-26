# Independent review of the all-field Wilson–Majorana stiffness comparison

OpenAI Codex, independent review for Li Botao. Consider the original thermal Wilson gluino on a funded torus of side $N$, volume $V=N^4$, total Wilson plaquette price $E$, and fine stiffness $\beta$. At real $1/N\le v\le1$, let $P_v$ be the original oriented Pfaffian, $Q_N(v)$ its value at flat links with the same spin boundary conditions, and $h=(1+|\log v|)^2$.

**All fields and torus holonomy.** In the centered coordinate frame rooted at $x$, a nonwrapping changed adjoint bond at fixed displacement $y$ satisfies
$$
 V^{-1}\sum_{\substack{x\ \mathrm{fine\ sites}}}\|R^x(y)-I\|_{\rm HS}^2
 \le C(1+d(y,0))^2 E/V .
$$
Indeed its coordinate path is a product of at most $C(1+d(y,0))$ conjugated face holonomies. Squaring and averaging the translated face list gives the bound. A crossing of the centered coordinate cut instead has $d(y,0)\ge N/2-1$ and bounded adjoint chord. Including these bonds gives the bound with $E/V+N^{-2}$ for all displacements. The torus thermal sign multiplies the same bare hopping block in both frames and is independent of its color. In the [rooted second-order resolvent identity](funded_ward_sector_review.md), the free inverse is color scalar. Thus the trace in the linear term uses $\operatorname{tr}(R-I)=-\|R-I\|_{\rm HS}^2/2$ also for reversed hops. The quadratic term uses both squared endpoint bounds and the middle inverse norm $1/s$ at positive mass $s$. Integrating along the positive real ray gives $|\log(P_v/Q_N(v))|\le C h(E+N^2)$ at every field. The physical Pfaffian is real along this ray, has no zeros by accretivity, and is positive by its monic coefficient at infinity.

Retaining the cut indicator gives a sharper error. In one coordinate direction the forward and backward unitary translations act on the two complementary Wilson spin projections. Their sum is unitary, so the sum of the four directional hopping operators has norm at most four. A displacement of graph length at least $D=\lfloor N/2\rfloor-3$ has no contribution from the first $D$ terms of the free Neumann series. The squared Hilbert–Schmidt norm of the corresponding row or column restricted to these displacements is at most
$$
 12s^{-2}(4/(4+s))^{2D}.
$$
Both neighboring free factors at a crossing bond in the linear term are in this tail. In each quadratic endpoint square, the sum has bounded hop multiplicity and the crossing bonds use the same tail estimate. The resulting crossing cost in the log ratio is bounded by
$$
 CV\int_v^\infty (1+s^{-1})s^{-2}(4/(4+s))^{2D}\,ds
 \le C Vv^{-2}e^{-cNv}.
$$
On $v\le s\le1$ use $(4/(4+s))^{2D}\le C e^{-cNs}$ and integrate the powers. On $s\ge1$, take out $(4/5)^{2D}$. Consequently $|\log(P_v/Q_N(v))|\le \kappa E+b$ with $\kappa=C h$ and $b=\min(C hN^2,CVv^{-2}e^{-cNv})$, after choosing common constants.

**History laws and their normalizations.** Write $Z_{\rm g}(b')$ for the unnormalized pure partition at stiffness $b'$. Let $\mu$ be the normalized pure law at $\beta$, and $\nu_v=(P_v/\mathbb E_\mu P_v)\mu$. On adjoining any given sequence of original normalized October gauge kernels to the three initial laws, write $\mathbb E_{b'}$ for the expectation initiated with pure stiffness $b'$ and $\mathbb E_{\nu_v}$ for the physical positive-mass expectation. Integration against any nonnegative bounded test $f$ of the retained history preserves the pointwise order. Dividing its upper by the lower partition, and conversely, gives
$$
 e^{-2b}\frac{Z_{\rm g}(\beta+\kappa)}{Z_{\rm g}(\beta-\kappa)}\,\mathbb E_{\beta+\kappa} f
 \le \mathbb E_{\nu_v} f\le
 e^{2b}\frac{Z_{\rm g}(\beta-\kappa)}{Z_{\rm g}(\beta+\kappa)}\,\mathbb E_{\beta-\kappa}f.
$$
All three histories retain the same original conditional kernels. Only the initial pure stiffness is shifted. At $v=1/\beta$ both shifts are positive eventually on the funded sequence. At other $v$, if the expression at $\beta-\kappa$ is to be used as a positive-stiffness Wilson comparison, one must retain $\kappa<\beta$.

Suppose $\kappa\le\beta/8$, and choose $q=\beta/(4\kappa)\ge2$. The [four-orientation pure moment](../signed_window/arbitrary_sea_rough_low_modes.md) gives $\log\mathbb E_\mu e^{\beta E/4}\le CV$ and $\mathbb E_\mu E\le CV/\beta$. Thus for $w=P_v/Q_N(v)$, Jensen and the same exponential moment give $|\log\mathbb E_\mu w|\le C(b+\kappa V/\beta)$ and $\log\mathbb E_\mu w^{\pm q}\le qb+CV$. Both relative entropies of $\nu_v$ and $\mu$ are bounded by $C(b+\kappa V/\beta)$, using the positive and inverse likelihood moments and Jensen. Their joint histories have exactly the same entropies if the fine initial field is retained; any projection decreases them. For a history event $A$, Hölder in the forward and inverse directions gives
$$
 e^{-C(b+\kappa V/\beta)}\mu(A)^{1+1/q}
 \le\nu_v(A)\le e^{C(b+\kappa V/\beta)}\mu(A)^{1-1/q}.
$$
For the lower, apply Hölder to $(w\mathbf1_A)^{q/(q+1)}w^{-q/(q+1)}\mathbf1_A$. This transfers upper and lower logarithmic rates, including infinite rates, at any speed strictly dominating $b+\kappa V/\beta$ when $\kappa/\beta\to0$. Convergence in total variation of the entire fine law would require additional information.

**Critical real mass and source degree.** At $|m|\le M/\beta$ take $v=1/\beta$, $h'=(M+1)v$. Min–max applied to the nonnegative difference
$$
 (D_0+h')^*(D_0+h')-(D_0+m)^*(D_0+m)
 =(h'-m)(D_0+D_0^*+(h'+m)I)
$$
orders every paired Wilson singular value. At $h'$ every paired value is at least $h'$. The [complementary comass formula](../signed_window/minor_domination.md) then yields $v^k F_k(m)\le P_{h'}$ for every source degree $2k$. With $W_U$ the Hermitian part of $D_0$, the [site heat estimate](../mass_root/physical_low_rank.md) and accretive factorization bound $|\operatorname{Tr}(D_0+s)^{-1}|\le\operatorname{Tr}(W_U+s)^{-1}\le C(V+1/s)$. Integration over $[v,h']$ gives $P_{h'}\le e^{C_MV/\beta}P_v$ pointwise. The bounded operator norm $\|D_0+m\|\le13$ gives $F_k(m)\ge13^{-k}|P_m|$, including exact kernels. The [canonical thermal transfer](../signed_window/minor_domination.md) gives
$$
 Z_m/Z_v\ge [(1-M/\beta)/(1+1/\beta)]^{6V}\ge e^{-C_MV/\beta}.
$$
These equations preserve the original physical orientation and vacuum normalization.

If $\nu_k$ is the positive law normalized by $\mathbb E_\mu F_k(m)$, it follows that $d\nu_k/d\nu_v\le (13\beta)^k e^{C_MV/\beta}$. For every $k=o(V)$ this can be sharpened by replacing $h'$ in the pointwise estimate by $\max((M+1)v,k/V)$, which is at most one eventually. Its integrated cost relative to $P_v$ is at most $e^{C_M V/\beta+Ck}$, while the cofactor costs at most $(V/k)^k$ for $k>0$. Hence
$$
 \log\|d\nu_k/d\nu_v\|_\infty\le C_M V/\beta+Ck+k\log(13V/k)=o(V)
$$
with the last two terms taken as zero at $k=0$. This proves the corresponding forward relative entropy bound to $\nu_v$. For entropy to $\mu$, multiply that likelihood bound by $d\nu_v/d\mu$ and use the latter's second moment. The same bounds pass to the full joint histories. For the signed, unnormalized source integral on $A$ divided by its actual signed vacuum, the positive variation is bounded by $\nu_v(A)$ times $\beta^k e^{C_MV/\beta}$, or by the sharpened $e^{o(V)}$ factor at every $k=o(V)$. These statements give upper rates for positive source variation and signed event magnitudes. The negative-mass fieldwise Pfaffian can change sign. Its signed gauge law supplies neither a probability relative entropy nor a reverse inequality for general signed events.

**Entropy at all source degrees.** Fix the action cap $E\le JV/\beta$. In (3) of the [gauge-covariant momentum packet calculation](all_mass_source_spectra.md) set the spatial and temporal packet width to an integer of order $\beta^{1/4}$. The discrete thermal momentum grid resolves the same identity. Indeed the elementary Fourier sum vanishes unless two offsets are equal modulo $N$, and both offsets lie in a box of diameter less than $N$ per coordinate. The antiperiodic shift leaves the equal-offset sum unchanged. For each of the $V$ centers, $V$ momenta and twelve orthonormal free eigenvectors, couple its signed free eigenvalue to the spectral probability of the corresponding unit packet for the actual Hermitian Wilson operator. Give every such triple weight $1/(12V^2)$. The marginals are exactly the two empirical eigenvalue laws by identity resolution and unit packet norms. Their mean squared displacement is at most $C_J\beta^{-1/2}$ by the squared residual (3). Taking absolute values decreases the cost and the ordered matching minimizes quadratic transport on the line. The double multiplicity of each skew amplitude then gives this same mean squared bound on the sorted paired singular amplitudes.

For $|m|\le M/\beta$, the [curvature rank estimate](../mass_root/wilson_curvature_singular_rank.md) and four-dimensional heat count give, for the number $n(u)$ of paired singular amplitudes below $u$ on the action cap,
$$
 n(u)/V\le C_J(\beta^{-1}+u^4+V^{-1}).
$$
This includes the flat field. Choose a constant $K_J$ larger than the resulting constant in $\beta n(\beta^{-1/4})/V$ on both fields. For $k\ge K_J V/\beta$ every retained amplitude exceeds or equals $\beta^{-1/4}$. Its mean inverse square over the retained list, with normalization $1/V$, is at most
$$
 C+2\int_{\beta^{-1/4}}^1 C_J(\beta^{-1}+u^4+V^{-1})u^{-3}\,du\le C'_J.
$$
The two retained inverse-square sums and the paired squared transport bound in Cauchy–Schwarz therefore give $|\log(F_k/F_k^{\rm flat})|\le C_J V\beta^{-1/4}$ on the cap. The empty retained list gives the exact product one.

For every degree, $F_k\le 13^{6V}$, while the flat lower $F_k^{\rm flat}\ge13^{-k}|Q_N(m)|\ge e^{-CV}$ is independent of $J$. To check it even at negative real $m$ in the stated range, near zero momentum each flat singular amplitude is at least $|\sin p|\ge c|p|$. Away from zero the Wilson scalar symbol plus $m$ stays bounded away from zero at large $N$. The thermal momentum grid has minimum norm $\pi/N$, and the four-dimensional normalized sum of $\log^-|p|$ is uniformly bounded. Hence the positive first and second moments of $F_k/F_k^{\rm flat}$ on the failed cap are bounded by $e^{-(J/4-C)V}$. Choose $J$ before $K_J$. The good-cap lower bounds its first moment below by $e^{-C_J V\beta^{-1/4}}/2$. Jensen with the second moment of the normalized likelihood consequently gives $D(\nu_k\Vert\mu)\le C_M V\beta^{-1/4}$ for these degrees. For $k<K_J V/\beta$ the preceding positive-reference domination costs only $C_{J,M}V(1+\log\beta)^2/\beta$. This establishes the forward specific entropy bound $C_M\beta^{-1/4}$ uniformly for $0\le k\le6V$ and for projections of the common histories.

**Reverse entropy and prescribed events.** Fix $p\ge1$, a bounded real sequence $b_N$, and the mass $m=-b_N/\beta+x/\beta^p$ with a fixed real displacement $x$. Fix a bounded interval of such displacements and write $v=1/\beta$. In the variable $w=z/v$, at each individual fine field use the entire function
$$
 f_U(w)=\frac{P_{vw}(U)}{P_v(U)}
 \exp\!\left[-\frac{v(w-1)}2\operatorname{Tr}(D_0+v)^{-1}\right].
$$
It equals one at $w=1$. For a fixed disk containing the measured bounded $w$ interval with a fixed margin, the inequality $\log\det[(I+B)^*(I+B)]\le2\operatorname{ReTr}B+\|B\|_{\rm HS}^2$ gives
$$
 \log |f_U(w)|\le\tfrac14 v^2|w-1|^2\|(D_0+v)^{-1}\|_{\rm HS}^2
 \le C V v^2(1+\log\beta).
$$
This uses the squared scalar heat trace through the accretive inverse factorization. Jensen at $1$ bounds the number of zeros in a smaller disk by $CVv^2(1+\log\beta)$. Divide by the corresponding disk Blaschke product and apply Harnack on a still smaller disk containing the measured real interval. For every zero $a$ the integral of $|w-a|^{-1/2}$ on that interval is uniformly bounded. Hölder over the zeros therefore bounds the integral of $\exp(\log^-|f_U(w)|/[CVv^2(1+\log\beta)])$ by a constant, with an enlarged absolute factor in the denominator. The zero-free case follows directly from Harnack. All bounds are uniform over the fine fields. Restoring the real tangent costs at most $CVv$ by the site trace bound.

For a prescribed probability law on fine fields or a full gauge history, apply convexity to put its expectation of $\log^-|f_U|$ inside the exponential and integrate in the real $w$ variable. A union over $M_N$ prescribed laws and the affine Jacobian $v\beta^p$ show that for almost every fixed $x$, eventually for every one of these laws,
$$
 \mathbb E\log^-(|P_m|/P_v)
 \le C Vv+C Vv^2(1+\log\beta)[\log(2+M_N)+(p+3)\log(2+\beta)] .
$$
Indeed the exceptional lengths are bounded by $C\beta^{-3}$ per mesh after this choice of threshold. The fixed-period funded refinements have $\beta$ bounded below by a positive multiple of the refinement index. A countable exhaustion covers all real $x$. The prescribed laws may change with the mesh but are independent of $x$.

For a direct sharper version, let $\lambda$ range over eigenvalues of $D_0$ with algebraic multiplicity and $|w|\le R$ on the measured interval. On the invariant Schur subspace where $|\lambda|\le2(R+1)v$, the trace of $W_U$ is at most $2(R+1)v$ times its dimension. The spectral inequality $W_U\ge4(R+1)v\,\mathbf1_{W_U>4(R+1)v}$ and the scalar heat count bound this dimension by $C_R(1+Vv^2)$. For the other eigenvalues the sum of the absolute logarithmic changes from $v$ to $vw$ is bounded by $C_Rv\sum_\lambda (v+|\lambda|)^{-1}\le C_Rv\|(D_0+v)^{-1}\|_1\le C_R Vv$. Here the sum of the absolute eigenvalues is at most the trace norm, also for nonnormal matrices. For each retained root the negative logarithm of its modulus ratio is bounded by $C_R+\log^-|w+\lambda/v|$. Applying the same Hölder integral to these individual roots yields the preceding bound with the factor $1+\log\beta$ multiplying $Vv^2$ removed. The log modulus of the oriented Pfaffian ratio is half that of the determinant ratio by the Pfaffian square identity.

Choosing the pure probability as a law gives a lower for its expectation of $\log F_k(m)$ from $F_k\ge13^{-k}|P_m|$. Combining it with the upper on $\mathbb E_\mu F_k$ and the two-sided entropy at $v$, one obtains $D(\mu\Vert\nu_k)\le C_{M,p}V(1+\log\beta)^2/\beta$ for $k<K_J V/\beta$, for almost every $x$ and all sufficiently large meshes. The same full-measure set applies to all such degrees. For $k\ge K_JV/\beta$, on every field the [kinematic singular count](../mass_root/physical_low_rank.md) gives $n(u)/V\le C[(u+|m|)^2+V^{-1}]$. Thus every retained amplitude is at least $c/\sqrt\beta$ for large $N$, with $c>0$ sufficiently small. Integrating this count against $du/u$ from $c/\sqrt\beta$ to one gives $\log F_k\ge-C_M V$ uniformly on all fields at these degrees. The failed cap's pure expectation of the negative log is then exponentially small; the good cap has the two-sided packet comparison above. This proves the reverse entropy bound $C_MV\beta^{-1/4}$ for the high degrees at all the stated masses. Hence for almost every displacement the all-degree specific entropy bound holds in both directions on the common histories and their marginals.

For a specified non-null gauge-history event take the conditioning law $\nu_v(\cdot\mid A)$ in the same calculation. Then Jensen and $F_k\ge13^{-k}|P_m|$ give
$$
 \mathbb E_{\nu_v(\cdot\mid A)}(F_k/P_v)\ge
 13^{-k}\exp[-\mathbb E_{\nu_v(\cdot\mid A)}\log^-(|P_m|/P_v)].
$$
The unconditional upper is $\beta^k e^{C_M V/\beta}$. Together with forward domination, these give $|\log\nu_k(A)-\log\nu_v(A)|=o(V)$ simultaneously at all $k\le K V/\beta$ for each fixed $K$ and each of the prescribed event conditionings, whenever $\log(2+M_N)=o(\beta^2)$ in the sharper version. Null sets may depend on the prescribed event family. For degrees above $K_J V/\beta$ the good-cap two-sided comparison and the unconditional high-degree comass lower apply. In particular, for a prescribed sequence of events of finite volume-speed cost, choose $J$ large enough to absorb that cost and then $K_J$; the exponential probability rates agree at every degree. Upper rates of $-\infty$ follow by the bounded high-degree likelihood $e^{C V}$ and low-degree domination. These are positive comass event probabilities.

**Original signed Ward marks.** At each mesh specify at most $\beta^q$ times in the funded interior interval, with fixed $q\ge0$, independently of the measured displacement. Let $Y$ denote the actual oriented mixing mark on one fine field, or the numerator or fitting determinant mark on two independent fine fields, including both terms and all physical spatial sums. Let $k=1$ or $k=2$ accordingly and take the product pure probability $\mu^k$. The [sector estimate and its local zero count](funded_ward_sector_review.md) give, writing $\delta=\beta^{-2/3}(1+\log\beta)^5$,
$$
 \log\frac{|\mathbb E_{\mu^k}Y|}{(Z_v/Z_{\rm g})^k}\ge -CV\delta(1+\log\beta)
$$
for almost every fixed $x$, at every selected time on every sufficiently large mesh. In the real small-value bound take the threshold $(p+q+3)\log(2+\beta)$ before multiplying by the number of times and the affine mass Jacobian. The resulting exceptional lengths are summable. Restoring the scalar pressure tangent at these real masses costs $O_M(V/\beta)$.

The fieldwise two-row cofactor comparison, spin contractions, bounded bare clovers and polynomial number of spatial terms give $|Y|\le e^{C_M V/\beta+O(\log N)}\prod P_v$ on the $k$ independent fine fields. The absolute mark therefore satisfies
$$
 0\le\log\frac{\mathbb E_{\mu^k}|Y|}{|\mathbb E_{\mu^k}Y|}
 \le C V\delta(1+\log\beta).
$$
Since $\mathbb E|Y|\ge|\mathbb E Y|$, the likelihood of its own normalized absolute law relative to $\nu_v^{\otimes k}$ is also bounded by $\exp[CV\delta(1+\log\beta)]$. Multiplying by the positive-reference likelihood and applying its second-moment bound gives $D(\nu_{|Y|}\Vert\mu^k)\le CV\delta(1+\log\beta)$. This estimate applies to the actual undivided physical fit marks. The existence of a physical numerator zero with nonzero fitting determinant remains open.
