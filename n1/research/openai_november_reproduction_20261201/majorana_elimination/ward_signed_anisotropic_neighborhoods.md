# Both Ward signs on the same interacting trajectory

Wilson–Majorana B08.3.3, [issue 107][issue], input [28ed2663][input]. Keep the spatially periodic, temporally antiperiodic regulator, $N=3t$, $V=N^4$ and $\beta=4\log N$. Set $m=-d$, where $0<d\le 1/2592$ may depend on $N$ and $\log(1/d)=o(\log N)$. This includes both the fixed negative cap and the [running mass](ward_center_mass_cost.md) $-12/(25\beta)$ for all sufficiently large $N$. The [November QCD Schur formula][qcd] integrates a gapped block with its marked legs. Here we use the exact Wilson inverse in neutral and charged color blocks, retaining all four inverse blocks in the insertion. The [chiral marked functional][su5] uses the original partition. Denote ours by $Z_N$.

There are two gauge-, translation- and center-saturated events on which the **original restricted** Ward numerators have opposite strict signs. The positive numerator has a negative fitting determinant; the negative numerator has a positive fitting determinant. Each determinant uses two independently integrated histories. If $P_{\mathcal A,\mathcal A}$ is the undivided contribution with both histories in either event and $\widehat\delta_{\mathcal A,\mathcal A}$ the corresponding denominator, then
$$
 \liminf_{\substack{N\to\infty,\ 3\mid N\\\mathrm{cubic\ tori}}}
 \frac{\log\bigl(|P_{\mathcal A,\mathcal A}|/Z_N^2\bigr)}
      {V\log N}\ge-6-112\limsup d^2.                               \tag{1}
$$
The same bound holds for $|\widehat\delta_{\mathcal A,\mathcal A}|/Z_N^2$. At the specified running mass the lower rate is $-6$. The two original gauge weights on these events are fixed by the action.

## The clovers at the two centers

Take the quantized Cartan flux in plane $(2,3)$ with plaquette angle $\theta_N$ the nearest multiple of $2\pi/N^2$ to $5d$. Use the periodic seam links of the [unit-flux construction][flux] multiplied in angle by the integer flux. In direction 1 use the spatially constant Cartan link of angle $u z$, where $u=d/10$. In one block of $t$ times the word $z=(0,1,1,0,0,-1,-1,0)$ is repeated $q=\lfloor(t-1)/8\rfloor$ times, then padded by at least one zero. Use three successive blocks of this word, either all with positive sign or with signs $(1,1,-1)$. The temporal links are identity. All plaquette angles except the magnetic flux and the temporal increments in direction 1 vanish. Both choices have the same Wilson action. For all sufficiently large $N$, $|\theta_N-5d|\le\pi/N^2<d/100$.

The magnetic clover is constant of magnitude $B=2\sin\theta_N$. The two adjacent temporal sine leaves give the electric clover. Within each block it is $\sin u$ times $(1,1,-1,-1,-1,-1,1,1)$ repeated $q$ times and then zero, with the block sign. This follows by subtracting the preceding link label from the following label, since each individual increment is $0$ or $\pm u$. Write $X(j)$ for the uniformly translated product of electric clovers at lag $j$. The mean product of adjacent block signs is $k=1$ or $-1/3$. The exact central value and the two neighboring values are
$$
 X(t)=\sin^2u\,k\frac{8q}{t},\qquad
 X(t+1)=X(t-1)=\sin^2u\,k\frac{4q-1}{t}.
$$
Each complete length-eight cyclic adjacent sum is four. The internal sum is $4q-1$, and the compulsory zero removes both cross-boundary pairs. At fixed offsets $s$ divisible by eight, $X(t-s)=X(t)+O((1+|s|)d^2/t)$ by excluding the bounded number of sites crossing the padding or the seam.

At the centers the clovers select neutral color and zero spatial momentum. Put $a=1-d$, $f=a^{t-1}/(1+a^N)$, $b=a^{N-t-1}/(1+a^N)$ and $\kappa=(a-a^{-1})/2$. The spin propagator is $b(I+\gamma_0)/2-f(I-\gamma_0)/2$. The distinct electric and magnetic bivectors give zero mixed trace. In particular $p_+(t)=2B^2b-2X(t)f$ for the full positive temporal spin. The two electric-only spins sum to $-2X(j)(a^{j-1}+a^{N-j-1})/(1+a^N)$ at any of the indicated clocks.

In the [original determinant calculation with unequal central and adjacent correlations][windows], put $X_1=k(4q-1)\sin^2u/t$. At the centers the original vacuum-divided determinants are exactly
$$
 8\kappa^2 X_1 B^2(f^2-b^2),\qquad 8\kappa X_1 B^2(f^2-b^2).
$$
The undifferentiated row coordinates are $O(d^2 f)$ and the centered coordinates $O(d^3 f)$. Since $b/f=a^t\to0$, the magnitudes of the two displayed determinants are bounded below by fixed positive multiples of $d^6 f^2$ and $d^5 f^2$, respectively. This uses $|k|\ge1/3$ and $|\kappa|\ge d$.

## Elimination of the charged colors in a full link neighborhood

On every link allow an additional Cartan angle of magnitude at most $c d^2$ and a transverse rotation of magnitude $\eta=c d/\sqrt N$. Here $c>0$ is a single sufficiently small constant independent of $d,N$. The transverse rotation is the exponential in the two perpendicular Pauli directions, multiplying the Cartan link. All independent nonabelian link coordinates are included.

First keep only the perturbed Cartan angles. For either charged color let $T_2,T_3$ be the spatial unitary covariant shifts. On a unit vector $v$, put $x_i=\|(T_i-I)v\|$ and $W=(x_2^2+x_3^2)/2$, the sum of the two positive Wilson forms. The charged adjoint plaquette phase has angle within $8cd^2$ of $\pm2\theta_N$. Consequently
$$
 \|T_2T_3-e^{\pm2i\theta_N}T_3T_2\|\le8cd^2,qquad
 |\langle v,[T_2,T_3]v\rangle|\le2x_2x_3\le2W .
$$
For the second inequality expand each shift about identity and use $\|(T_i^*-I)v\|=x_i$. Also $\operatorname{Re}\langle v,T_3T_2 v\rangle\ge1-(x_2+x_3)^2/2\ge1-2W$. Together these imply
$$
 (2+4\sin\theta_N)W\ge2\sin\theta_N-8cd^2,\qquad W\ge4d .
$$
The final bound uses $4.99d\le\theta_N\le5.01d$, $d\le1/2592$ and $c\le1/100$. The other spatial Wilson forms and the temporal form are nonnegative at zero tilt. Subtracting $d$ leaves charged Hermitian part at least $3d$. The transverse links change the charged compression by $O(\eta)$. Conjugating by $\exp(\rho\,\mathrm{dist}(j,j_0))$, with cyclic temporal distance and $\rho=5d/4$, changes the two temporal hops by at most $2(e^\rho-1)<13d/5$. The inverse charged time block is therefore bounded by $C d^{-1} e^{-\rho\,\mathrm{dist}(j,j_0)}$ with an absolute constant. The temporal seam is retained by this conjugation.

The neutral block at zero transverse rotation is exactly free for every choice of the Cartan angles. The free inverse from time $j$ to $j_0$ has norm at most $C a^{\mathrm{dist}(j,j_0)}$ uniformly in $d,N$. Indeed the [free Wilson pole formula][free] has $e^{-E_{\mathrm f}}\le a$, both pole residues bounded by $3/(2a)$, and antiperiodic denominator $1+e^{-NE_{\mathrm f}}\ge1$. The zero-lag contact is bounded in the same units. The transverse adjoint rotation has neutral diagonal equal to $1+O(\eta^2)$ and neutral-to-charged blocks $O(\eta)$.

For the zero-lag estimate, let $A=a+\sum_{i\;\mathrm{spatial\ axes}}(1-\cos k_i)$ at spatial momentum $k$. In the free inverse the temporal sine averages to zero over antiperiodic momenta $p_0$. Split $A-\cos p_0=(\cosh E_{\rm f}-\cos p_0)+(A-\cosh E_{\rm f})$. The average of $(\cosh E_{\rm f}-\cos p_0)^{-1}$ is $\tanh(NE_{\rm f}/2)/\sinh E_{\rm f}$ by the antiperiodic image sum. The [Wilson pole identity](finite_thermal_negative_ward.md#pole-and-spatial-zero-mode) bounds both $|A-\cosh E_{\rm f}|$ and the norm of the spatial sine vector by $\sinh E_{\rm f}$. Division by $2A$ gives contact norm at most $3/(2A)\le3/(2a)$.

Now conjugate the whole operator by the time weight $w_j=a^{-\mathrm{dist}(j,j_0)}$ for any fixed time $j_0$. Its tilt $-\log a<5d/4$ leaves the charged inverse bounded by $C/d$ in the operator norm on all time slices. The neutral diagonal perturbation is $O(\eta^2)$ and both mixed hops are $O(\eta)$ in this norm even after conjugation, since their temporal range is one. The difference of the neutral Schur complement from the free neutral operator therefore costs at most $C\eta^2/d$. Each block of the conjugated free inverse has norm at most $C$ by the triangle inequality for cyclic distance. Each block row or column has operator norm at most $C\sqrt N$ by Cauchy–Schwarz; the whole inverse costs at most $CN$. In the resolvent expansion place the free block row and column on the outside and bound the interior geometric series in the full operator norm. Each block of the conjugated difference costs at most
$$
 \frac{CN\eta^2/d}{1-CN\eta^2/d}\le C'c^2d .
$$
Choosing $j_0$ to be the source slice of each block gives error $C'c^2d\,a^r$ at cyclic separation $r$. To restore the mixed inverse blocks, the charged exponential at tilt $5d/4$ has row and column sums at most $C/d^2$ after weighting by $a^{-r}$, since $5d/4+\log a>d/5$. Thus the mixed blocks cost $C(\eta/d^2)a^r$ and the charged inverse block costs
$$
 C d^{-1}e^{-5dr/4}+ C(\eta/d^2)^2 a^r .
$$
These follow by restoring both mixed legs in the block inverse. For $r=t-O(1)$ the first term divided by $a^r$ vanishes faster than any fixed power of $d$ as $N\to\infty$. This follows from $d=N^{-o(1)}$ and $\rho+\log a>d/5$.

Each endpoint clover multiplier on a representative has norm $O(d)$ and differs from its anchor value by $O(cd^2+\eta)$. The normalized spatial slices have unit norm. The preceding block estimates give a uniform $O(cd^3)+o(d^3)$ error in every undifferentiated coordinate after division by $a^r$ at the three physical cuts and the earlier fixed offsets. The same estimate holds for centered rows in units of $f$ by subtracting their two values. It includes all spatial modes and both mixed marks.

Now sum every fundamental lift with its original Wilson weight. The adjoint propagator is identical. Even on a nonflat center lift each clover has norm $O(d)$, since each signed leaf retains its traceless magnitude. Each underlying representative plaquette has half-trace above $15/16$. The [six-face contour bound][flux] therefore gives probability at most $66N^{-21}$ of a nonflat center sheet, uniformly in the neighborhood. The induced row error is $o(d^3 a^r)$. The Pfaffian at the Cartan reference is positive: its charged blocks remain invertible from $m=-d$ to positive mass by accretivity; the flat neutral block retains the antiperiodic gap through zero mass. At fixed $m=-d$ its inverse norm is $O(1/d)$ (the flat free singular gap is at least $d$). A transverse perturbation of size $O(\eta)=o(d)$ keeps this orientation and gap everywhere in the neighborhood.

Taking $c$ sufficiently small preserves the signs and fixed lower margins on the determinant scales found above, first for all conditional one-history means and then for the corresponding independent-history products. Indeed the centered row errors are $O(cd^3f)+o(d^3f)$ while each leading product has a fixed strictly positive coefficient in its own scale. Integrating the uniform boxes in the positive restricted oriented vacuum keeps these bounds. Gauge and translation saturation preserves the complete origin averages.

## Signed gauge mass and the required exterior

Fix the spanning-tree links to their anchor values by rooted Haar gauge fixing. The other $3V+1$ fundamental links are independent Haar variables before the Wilson weight. In a fixed local chart about the Cartan circle each permitted section on an off-tree link has Haar measure at least $C_c d^2\eta^2=C'_c d^4/N$. The two transverse coordinates have radius $\eta$ and the one angular coordinate has width $2cd^2$. Translation on the compact group makes the constants independent of the anchor link, including links at the quantized flux seam.

Use the representative section just described for a lower bound on the mass of its gauge-, center- and translation-saturation $\mathcal A$. The center sum in the marks above was over its entire fiber. The anchor magnetic action per site is at most $(5.01d)^2/2$, and the electric action per site at most $(2u)^2/2$. On the section the increase is at most $48cd^2$ by the four-leaf product bound, hence $E/V<14d^2$. The positive Pfaffian exceeds $(C d)^{6V}$ by the gap. Its global modulus is at most $8^{6V}$. Therefore the original normalized mass satisfies
$$
 \frac{Z_{\mathcal A}}{Z_N}\ge
 (C'_c d^4/N)^{3V+1}\, e^{-56d^2 V\log N}\,(C d/8)^{6V}.
$$
Taking its logarithm and using $\log(1/d)=o(\log N)$ gives lower rate $-3-56\limsup d^2$. Two independent copies give (1), since $\log(d^6 f^2)=o(V\log N)$.

For an exact rate at a fixed or varying negative endpoint, take the tree-fixed section with $c$ replaced by $c/(1+d^2\log N)$ in all three link widths. Define $\mathcal A$ to be the gauge, center and translation saturation of **this section**. All pointwise sign and conditional center estimates above hold on it. At the central field the four nonzero increments of each eight-letter word have absolute angle $d/10$. Every section representative satisfies, uniformly,
$$
 \frac{E}{V}
 =1-\cos\theta_N+\frac{4\lfloor(t-1)/8\rfloor}{t}(1-\cos(d/10))+o(1)
 =1-\cos(5d)+\tfrac12(1-\cos(d/10))+o(1).
$$
Every plaquette half-trace is positive there, so each change of fundamental center lifts leaves its action fixed or increases it. Gauge transformations and translations preserve the action.

To bound the Haar volume from above, first saturate the section under gauge transformations alone. In the rooted anchor gauge it is enough to take the union over the residual rotation at the root. On every site this rotation is conjugated by a fixed tree product, an isometry. On any off-tree link its action depends on the root rotation with Lipschitz constant at most two in quaternion chord distance. An $\eta$-net of $SU(2)$ costs at most $C\eta^{-3}$ rotations. For each net point enlarge the off-tree angular and transverse widths by $C\eta$, with $\eta=c d/[(1+d^2\log N)\sqrt N]$. The Haar volume of each enlarged chart is at most $C c^3 d^4/[N(1+d^2\log N)^3]$. Before the enlargement each chart has the same lower volume bound up to a fixed positive factor. The $3V+1$ off-tree links are independent in these Haar coordinates. Finally the $2^{4V}$ possible center changes and $V$ translations cost at most their cardinalities by the union bound; these actions preserve Haar volume and commute with local gauges up to relabeling. The logarithm of each extra factor divided by $V\log N$ tends to zero. Thus the Haar volume of this saturated section has logarithmic rate exactly $-3$.

The Pfaffian on these events in fact lies between $e^{-CV}$ and $e^{CV}$ uniformly in $d$. For a unit vector in the right singular subspace of $D_m$ below $s$, the positive Wilson form $\operatorname{Re}D_0$ has expectation at most $s+d$ by Cauchy–Schwarz. The minimax principle bounds the dimension by the number of eigenvalues of $\operatorname{Re}D_0$ below or equal to $s+d$. For $0<u\le2$ the latter count at $u$ is at most $e\operatorname{Tr}\exp[-(\operatorname{Re}D_0)/u]\le C(1+V u^2)$. To see this, expand the exponential of the sum of covariant nearest-neighbor shifts into paths. On any closed path the absolute spin-color trace of the transport is at most 12, including the temporal seam. The resulting scalar periodic trace is
$$
 \left[\sum_{\substack{k=0,\ldots,N-1\\\mathrm{one\!-\!dimensional\ Fourier\ modes}}}
 e^{-[1-\cos(2\pi k/N)]/u}\right]^4
 \le C(1+N\sqrt u)^4 .
$$
The last inequality follows by $1-\cos(2\pi k/N)\ge8\min(k,N-k)^2/N^2$ and the Gaussian integral. The established singular gap $c_0 d$, $Nd^2\to\infty$ and $s+d\le(1+1/c_0)s$ for $s\ge c_0 d$ give a singular count at most $C V s^2$ on $c_0d\le s\le1$. Integrating this count against $ds/s$ bounds the sum of the negative logarithms of singular values below one by $CV$. The positive Pfaffian is the square root of their full product.

The [signed partition floor](ward_low_action_excision.md) gives $Z_N\ge(1-d)^{6V}Z_{\rm g}(\beta)$, and $Z_N\le 8^{6V}Z_{\rm g}(\beta)$. The [pure-gauge pressure](single_history_ward_moments.md) therefore gives $\log Z_N=-(9/2)V\log\beta+O(V)$. With the chosen widths the action error in $\beta E$ is $O(V)$ since $d^2\log N/(1+d^2\log N)\le1$; rounding the magnetic flux and padding the electric word also costs $O(V)$ at this stiffness. The net, center and translation multiplicities have logarithm $O(V)$. Use the section alone for the signed mass lower bound and the entire saturation for the upper bound. The two estimates give the same first two orders,
$$
\begin{aligned}
 \log(Z_{\mathcal A}/Z_N)
 ={}&-\{3+4[1-\cos(5d)+\tfrac12(1-\cos(d/10))]\}V\log N\\
 &+12V\log d-9V\log(1+d^2\log N)+\tfrac92 V\log\log N+O(V).
\end{aligned}
$$
The restricted absolute numerator and denominator lie between positive constant multiples of $d^6 f^2$ and $d^5 f^2$, respectively, in restricted vacuum units. Their logarithms are $O(N+|\log d|)$. Thus at the original running mass $m=-12/(25\beta)$, on each of the two events,
$$
\begin{aligned}
 \log(Z_{\mathcal A}/Z_N)
   &=-3V\log N-\tfrac{15}{2}V\log\log N+O(V),\\
 \log(|P_{\mathcal A,\mathcal A}|/Z_N^2)
   &=-6V\log N-15V\log\log N+O(V),\\
 \log(|\widehat\delta_{\mathcal A,\mathcal A}|/Z_N^2)
   &=-6V\log N-15V\log\log N+O(V).
\end{aligned}
$$

There is also an unconditional one-history sign on the exterior of the positive-numerator event. On that event $p_+(t)$ has conditional mean at most $-C d^2 a^t$. Put $h=2048$ as in the [three-clock criterion][drop]. For the spin-summed electric diagonal its earlier-minus-later difference at $t-3h,t-2h$ has conditional mean at most $-C d^3 a^{t-3h}$: the two autocorrelations differ by $O(hd^2/t)=o(d^3)$, their common leading value is positive, and $1-a^h\ge d$. The reflected gluino is negligible in both readings. The estimates above permit the same choice of $c$ for this difference. In the complete signed vacuum the full spin is nonnegative. The full electric spin sum is nonincreasing up to the midpoint because its paired positive spectral weights multiply $\cosh[(N/2-j)x]$ for real transition energies $x$. Subtracting the restricted integrals, both **original normalized exterior integrals are strictly positive**, each with lower logarithmic rate $-3-56\limsup d^2$ on the same scale $V\log N$. The remaining mixed and exterior terms in the full two-history numerator can have either sign under the available bounds.

The full two-history Wronskian $W=-2(p_+\partial p_-+p_-\partial p_+)$ is nonnegative by its [positive transfer-pair expansion](physical_ward_secant_variance.md). At the two anchors $p_-(t)=2(B^2 f-X(t)b)$, $\partial p_+=-2\kappa(B^2b+X_1f)$ and $\partial p_-=2\kappa(B^2f+X_1b)$. Hence
$$
 W=8\kappa B^2[X(t)+X_1](f^2-b^2).
$$
On the positive-numerator event this is negative with magnitude at least $C d^5 f^2$. The uniform row bounds preserve that margin in its two independent restricted histories. Integrating each product in the original full normalization and subtracting the event square gives
$$
 W_{(\mathcal A\times\mathcal A)^c}>0,\qquad
 \liminf_{\substack{N\to\infty,\ 3\mid N\\\mathrm{cubic\ tori}}}
 \frac{\log W_{(\mathcal A\times\mathcal A)^c}}{V\log N}
 \ge-6-112\limsup d^2 .
$$
Here the exterior includes the two mixed-history terms. Its Wronskian uses $Z_N^2$ as denominator.

One can also isolate the dominant electric difference up to a vanishing minority correction. Let $l_0=t-4h$, $j=t-3h$ and $h=2048$. Use the original dominant electric diagonal $D_+$ and opposite-spin electric diagonal $U_-$ of [the earlier-clover test][drop]. In their full signed normalization,
$$
 D_+(j)-D_+(j+h)+
 \frac{R^R}{(R+1)^{R+1}}U_-(l_0)\ge0,\qquad
 R=(N-j-h-l_0)/h .
$$
Each reverse energy of magnitude $x$ costs $y^R(1-y)$ per unit opposite-spin early forward weight, where $y=e^{-hx}$. Its maximum is attained at $R/(R+1)$. Each forward transition helps. On the positive-numerator event the dominant diagonal difference is at most $-C d^3 a^j$ by the same translated autocorrelation estimate. The correction is $o(d^3 a^j)$ since its coefficient is at most $h/(t+6h)$, $|U_-(l_0)|\le C d^2a^{l_0}$, $h$ is fixed, and $td\to\infty$. The original signed exterior integral of this contrast is positive with lower logarithmic rate $-3-56\limsup d^2$.

Li Botao, human operator. OpenAI Codex, derivation. Internal OpenAI Codex reviewer transfer_review independently checked the charged shift bound, the neutral Schur estimates, both temporal arcs, the running-mass powers, both determinant signs and the exterior spin difference. The reviewer supplied the zero padding, uniform contact bound, singular-count argument and exterior contrasts, and checked the weighted block estimate and both entropy coefficients. [Exact word and constant replay](check_ward_anisotropic_neighborhoods.py)

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/28ed2663
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Grass/Schur.lean#L49-L78
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
[flux]: ward_matched_flux_orbits.md
[free]: ward_flux_haar_neighborhoods.md#a-time-slice-resolvent-bound-for-smooth-links
[windows]: ward_matched_local_windows.md
[drop]: ward_earlier_diagonal_drop.md
