# Summing the temporal plaquette signs in the physical Ward numerator

Wilson–Majorana B08, [Issue 107][issue]. Li Botao, human operator. OpenAI Codex. Input [ca41ac4d][input]. The November QCD `Transported` mark uses the same density under the insertion, and the chiral marked integral uses its original normalization. Here both the unmarked density and all the original marked Majorana cofactors are integrated over the same center variables. [QCD source][qcd] · [Chiral source][su5]

## Exact conditional sum at any cutoff

Multiply all spatial links in direction $j$ on time slice $h$ by a common sign $z_h$. Every adjoint link and every spatial plaquette stays fixed. The temporal plaquettes of orientation $(0,j)$ on bond layer $h$ acquire $\epsilon_h=z_hz_{h+1}$ with periodic indexing. The induced signs are uniform on $\prod_h\epsilon_h=1$ before Wilson weighting; there are two preimages of each pattern. The three spatial directions can be treated independently. The temporal spin seam stays in its original position.

For the chosen fundamental representative put $H_h=\beta\sum_{\boldsymbol x\;\mathrm{spatial\ sites}}q_{0j}(h,\boldsymbol x)$, where $q_{0j}$ is the fundamental plaquette half-trace, and $u_h=\tanh H_h$. Up to orbit-constant factors the normalized sign average of the Wilson density is
$$
 \prod_h\cosh H_h\left(1+\prod_hu_h\right).
$$
For any subset $S$ of layers the conditional Wilson expectation is
$$
 \mathbb E\left[\prod_{h\in S}\epsilon_h\right]
 =\frac{\prod_{h\in S}u_h+\prod_{h\notin S}u_h}{1+\prod_hu_h}.                 \tag{1}
$$
Indeed $1+\prod_h\epsilon_h$ projects the unrestricted counting probability to the even-parity probability; the two factorized sums give (1). The denominator is positive at every finite stiffness. A transported fundamental clover leaf in plane $(0,j)$ acquires exactly its face sign, also for a reversed leaf. Multiply its original value by (1) for the layers occurring an odd number of times in the product of leaves. Use the product of the three direction factors for a mixed mark. The undivided fermionic coefficient stays fixed on the orbit even at a Pfaffian zero. This formula applies term by term to the full clover source, to arbitrary finite products of leaves, and separately in both independent histories. The unrestricted Wilson–Majorana marked integral is preserved by disintegration. The same calculation on a chosen subset of layers allows flips only there with even total parity.

## Opposite physical signs at identical plaquette traces and identical Wilson operator

Let $N=3t\ge36$ be an admitted period and $d=\lfloor t/3\rfloor$. Use the [periodic Cartan unit flux][flux] in plane $(1,2)$, with plaquette angle $2\pi/N^2$. Keep the constant direction-three toron $\pi/(4N)$. Multiply the direction-one links by a spatially constant diagonal phase whose temporal increments on layers $0,d,2d,t$ are $\pi/2$ times $(+,-,-,+)$ or $(+,+,-,-)$ and are zero elsewhere. Each sequence has zero sum and defines periodic links. Their temporal primitives differ by integer multiples of $\pi$, so their adjoint Wilson operators agree entry by entry at every mass. The four affected plaquette layers have half-trace zero on both representatives. All individual plaquette conjugacy classes agree. With $V=N^4$ the action on either field is
$$
 E=4N^3+V[1-\cos(2\pi/N^2)].
$$
In the charged block, direction-three momentum gives a singular floor $\sin(\pi/(2N))$ by the toron argument in the flux proof. The free neutral block has no zero for $m>-1$. Continuation from positive mass fixes the positive Pfaffian on both fields. Average independently over the *entire* temporal and spatial translation orbit of each history, and, if desired, over local gauge transformations.

The electric clover equals the sum of the two neighboring plaquette sines. A pulse thus gives its sign on two slices. Except for the first to last pulse, every forward separation between pulse centers is at most $t-4$ and every wrapped separation is at least $2t$. At lags $t-1,t,t+1$ the electric autocorrelations are respectively $\pm(1,2,1)/N$, with the last pulse's sign. The magnetic clover is constant with magnitude $B=2\sin(2\pi/N^2)$. Mixed electric–magnetic traces vanish at zero spatial momentum. With $a=1+m$, the two free thermal factors are $f=a^{t-1}/(1+a^N)$ and $b=a^{N-t-1}/(1+a^N)$. Write $\kappa=(a-a^{-1})/2$. The [original Clifford traces][flux] give, in squared orbit vacuum units,
$$
 \widehat\delta=8\kappa(\pm1/N)B^2(f^2-b^2),\qquad P=\kappa\widehat\delta .          \tag{2}
$$
Here $P=\det(\bar\tau,\bar s)$ and $\widehat\delta=\det(\bar c,\bar\tau)$ are formed from the averaged mixing, current and mass rows. The central-lag electric correlation appears only in $\bar c$ and its contribution to this determinant cancels. At both negative endpoints and throughout $-1<m<0$ the two signs of $P$ are opposite. The action, Pfaffian, translation weights and vacuum normalization agree exactly.

Now average the center signs with their original Wilson probabilities. The subgroup flipping any even selection of the four traceless layers preserves the Wilson weight on **every** lift. The four bits are uniformly distributed with even parity on each such subgroup orbit. Each term with one electric leaf is a singleton character. At the three lags every surviving two-electric-leaf term uses two distinct pulses and is a pair character. Both characters have zero mean by (1). Magnetic leaves carry neither character. Thus the full center-averaged mixing row is zero and both independent-history determinants vanish at every mass on this example. If the four pulse angles are detuned while leaving the support fixed, (1) still applies. For $|u_h|\le v<1$ on the four pulses, the absolute two-pulse factor is at most $2v^2/(1-v^4)$; the singleton bound is $(v+v^3)/(1-v^4)$. These are bounds on individual marked terms conditional on the remaining signs.

## Strict reduction of absolute marked weight in every contrast direction

The contrast $P-\kappa\widehat\delta$ needs a second placement. Move the last pulse from $t$ to $t+1$. Now the three electric correlations $(X_-,X_0,X_+)$ are $\pm(0,1,2)/N$. The other separations again miss the three lag windows even after the clover smearing: their largest forward value is $t+1-d\le t-3$. The same even-parity cancellation gives zero center-averaged mixing row. To compute the contrast before averaging, write $c_E,c_B$ for the electric and magnetic parts of the mass row. The magnetic part of the current is $-\kappa c_B$ and its electric part is $-\tau$. At lag $t$, $c_E=2X_0(b-f,-b-f)$. The undifferentiated electric mixing row at a neighboring lag with correlation $X$ and thermal factors $b',f'$ is $2X(-b'-f',b'-f')$. Taking the centered difference yields
$$
 \det(c_E,\tau)=-4X_0(X_+-X_-)bf(a+a^{-1}),\qquad
 P-\kappa\widehat\delta=8\kappa bf(a+a^{-1})/N^2 .                           \tag{3}
$$

Take any nonzero real coefficients $(x,y)$ and fix $m>-1$, $m\ne0$. If $x\kappa+y\ne0$, (2) gives a pair of identical representatives with nonzero $xP+y\widehat\delta$. Otherwise (3) gives such a pair.

At $m=0$ use the last pulse at $t+1$, and replace the constant magnetic clover with the static $p=2\pi/3$ profile in [the full-time magnetic calculation, equation (2)][mag]. Its direction-two link angles vary in spatial coordinate one; the plaquette angle increments are $\arcsin[(\varepsilon/(2\sqrt N))\sin(pj)]$ for $0<\varepsilon\le1$. The three-step sum is zero. The electric pulse still uses direction-one links constant in space. The Cartan matrices commute, and their two clovers have disjoint spatial Fourier supports, so the mixed readings vanish. The direction-three toron still supplies the charged gap. Here $k_B>0$ is the magnetic mean square, and $V_t>0$ is the magnetic thermal sum in the cited equation. The magnetic mass and current rows have second entries $2k_B V_t$ and $-(9/5)k_B V_t$, respectively, since the magnetic mode has $\cosh E=8/5$ and $2(5/2-\cosh E)=9/5$. The uniform electric mode instead has $b=f=1/2$, $c_E=(0,-2X_0)$ and $\tau=(-X_+,0)$. Therefore
$$
 P=(9/5)k_B V_t X_+,\qquad
 \widehat\delta=2k_B V_t X_+-2X_0 X_+ .
$$
The two sign patterns give opposite nonzero $P$ and have the same even part $-4/N^2$ in $\widehat\delta$. Their two determinant pairs span the plane. The exact conditional mixing row vanishes on this modulated magnetic field by the same four layer characters.

In fact the shifted profile alone gives the complete conditional covariance. Use uniform magnetic flux when $m\ne0$ and the modulated magnetic field above when $m=0$. On the positive-pulse representative put $X=X_+=2/N$, $X_0=1/N$. Let $P_B$ denote its numerator, $\delta_B=\det(c_B,\tau)$ and $\delta_E=\det(c_E,\tau)$. Direct contraction gives
$$
\begin{array}{c|ccc}
 &P_B&\delta_B&\delta_E\\ \hline
 m\ne0&\kappa\delta_B&4B^2 X(b^2/a+af^2)&-4X_0Xbf(a+a^{-1})\\
 m=0&(9/5)k_BV_t X&2k_BV_t X&-2X_0X
\end{array}
$$
Only the product of the first and last pulse signs affects the rows. It is a uniform sign under (1) since four layers are traceless. Denote its independent values on the two histories by $\sigma_1,\sigma_2$. In the representative's divided vacuum units the exchange-symmetrized pair is exactly
$$
 (P,\widehat\delta)=\tfrac12(\sigma_1+\sigma_2)(P_B,\delta_B)
          +\sigma_1\sigma_2(0,\delta_E).
$$
The two displayed sign factors are orthogonal and have second moments $1/2$ and $1$. Thus the conditional covariance determinant is $P_B^2\delta_E^2/2>0$. For coefficients $(x,y)$ the conditional mean absolute contrast is
$$
 \tfrac12\big[\max(|xP_B+y\delta_B|,|y\delta_E|)+|y\delta_E|\big].
$$
The conditional signed mean is zero. Multiplication by the same positive squared vacuum factor recovers the undivided pair. Every nonzero contrast therefore takes both strict signs on this finite orbit. The signs persist on an open product neighborhood by continuity. Layer-sign averaging commutes with full translation averaging since translations permute the layer group and preserve the Wilson law.

Let $K$ be this full-translation pair kernel on the original pure Wilson product probability, with the fixed signed-vacuum normalization in each draw. Let $\overline K$ be its conditional expectation after integrating the layer signs independently. The open neighborhood has positive measure at every finite stiffness. The strict triangle inequality for its two conditional signs and conditional variance give
$$
 \mathbb E K=\mathbb E\overline K,\qquad
 \mathbb E|\overline K|<\mathbb E|K|,\qquad
 \operatorname{Var}(\overline K)<\operatorname{Var}(K).
$$
All these finite-volume undivided integrals exist. The improvement holds at **every** admitted period including zero mass and both negative calibration masses. At each fixed period both gains are continuous in the normalized contrast direction, mass and stiffness: the undivided integrands are continuous on a compact link space, the sign sums are finite and the signed partition is positive. Their minima are strictly positive on the unit circle times any compact mass and finite-stiffness intervals in the stated domain. The minima may depend on the period. The unrestricted mean and its lower-endpoint sign remain open.

## A polynomial variance bound on each full center orbit

Condition on the adjoint fields of the two histories. Write $V=N^4$, $s$ for the Wilson stiffness, $\rho$ for the Wilson weight on their fundamental link signs, and $\mathbb E_s$ for its normalized orbit average. An undivided exchange-symmetrized contrast $F=xP+y\widehat\delta$ is a sum of characters in those signs. Each term selects two clover leaves in each history. The time separation is at least $t-1$ before the one-step clover offsets, so the two leaves in one history have disjoint edges. Each plaquette has four distinct edges. Cofactors and adjoint transports are constant in the signs. Every surviving character thus has **exactly sixteen** distinct link factors, eight per history. Independent origin sums and exchanges preserve this degree. In particular the uniform full-center average is zero on every adjoint pair. If $F$ is nonzero on an orbit, it takes both strict signs there at any finite stiffness.

Let $g_e$ flip one fundamental link $e$ in either history. Summing $F-F\circ g_e$ over the $8V$ links counts each character sixteen times with factor two, giving $32F$. Write $r_e=(\rho\circ g_e)/\rho$ and $S=\sum_{e\;\mathrm{links}}(1-r_e)$. Change of signs gives $\mathbb E_s r_e=1$ and
$$
 32\,\mathbb E_s F=\mathbb E_s(FS)
                 =\mathbb E_s[(F-\mathbb E_s F)S].
$$
Six plaquettes meet $e$, whence $\mathbb E_s r_e^2\le e^{12s}$. If two distinct links share no face, $r_er_f=(\rho\circ g_eg_f)/\rho$ and its expectation is one. Otherwise they share one face; relative to the joint flip the two ratios include this face twice. Its half-trace has modulus at most one, hence $\mathbb E_s(r_er_f)\le e^{4s}$. Each link has eighteen such neighbors. Expanding $\mathbb E_s S^2$ and applying Cauchy–Schwarz proves
$$
 \operatorname{Var}_s(F)\ \ge\
 \frac{1024\,\mathbb E_s F^2}
 {1024+8V\,[e^{12s}-1+18(e^{4s}-1)]}.                                \tag{4}
$$
At $s=4\log N$, the exponentials in (4) equal $N^{48}$ and $N^{16}$. Thus the fraction of second moment removed by exact center integration has a polynomial lower bound on **every** adjoint pair. The inequality also bounds the squared signed mean relative to the second moment by the complementary fraction. Both statements integrate against any positive adjoint law. A Pfaffian or its sign which is constant on the orbit can multiply $F$. The undivided statements include singular fields. In each history separately the degree is eight and there are $4V$ links. Writing $A=4V[e^{12s}-1+18(e^{4s}-1)]$, the same calculation gives a squared-mean fraction at most $A/(A+256)$. Integrating out the first history preserves degree eight in the second, since their conditional signs are independent. Applying the bound twice gives $|\mathbb E_s F|^2\le[A/(A+256)]^2\mathbb E_s F^2$ for the physical pair.

For the temporal subgroup alone, a single electric face supplies the two distinct spatial-slice signs $z_h,z_{h+1}$. A magnetic face supplies none. The mixing insertion is electric, and separated leaves in each history use disjoint slice signs whenever they have the same direction. Consequently the possible character degrees are $2,4,6,8$. Here too every nonzero orbit has both signs. The $M=6N$ individual spatial-slice flips on the two histories have average operator $R$. Its eigenvalue on degree $j$ is $1-2j/M$. For $p(X)=\prod_{j\in\{2,4,6,8\}}(X-1+2j/M)$ one has $p(R)F=0$ and $p(1)=6144/M^4$. Each flip changes at most $2N^3$ faces and changes the Wilson action by at most $4N^3$. Changing variables gives $\|R\|_{L^2(\rho)}\le e^{2sN^3}$. Acting on the centered contrast with $I-p(R)/p(1)$ restores $F$ since $R$ fixes constants. Thus on each layer orbit
$$
 \operatorname{Var}_s(F)\ \ge\
 \frac{\mathbb E_s F^2}
 {[1+(1+e^{2sN^3})^4 M^4/6144]^2}.                                      \tag{5}
$$
The finite-stiffness strict absolute-weight reduction follows directly from the uniform zero mean on every nonzero orbit. For example, the two histories have at most $6V$ temporal faces whose signs can change. The largest to smallest layer weight ratio is at most $e^{12sV}$. The uniform positive and negative parts of $F$ have equal mass, so $|\mathbb E_s F|\le(1-2/(1+e^{12sV}))\mathbb E_s|F|$. No division by a Ward determinant is involved.

## Sharp variance and absolute-weight losses at the negative endpoint

Take $m=-1/2592$, $s=4\log N$ and $F=P$. Use two copies of the [uniform Cartan flux construction][flux], with one unit each in the disjoint planes $01$ and $23$. The angle is $\theta=2\pi/N^2$ on these two planes and zero on the others. Each original clover in its occupied plane has amplitude $B=2\sin\theta$. The electric and magnetic cross traces vanish at zero spatial momentum by the Clifford trace, and squaring the $23$ bivector gives the same magnetic traces as squaring the $12$ bivector in the cited calculation. The neutral block is free. The [small-curvature gap at fixed negative mass][fluxgap] applies to these plaquette angles for sufficiently large $N$. The two identical oriented vacua have positive product. Use vacuum units on this orbit and let $P_0$ be the no-defect numerator. With $a=1+m$, the cited thermal formulas give $P_0=8\kappa^2 B^4(f^2-b^2)\ge c_m B^4 a^{2t-2}>0$ eventually.

Suppose $l_i$ faces have negative sign in history $i$. Each changed face alters at most four clover sites, by at most $2B$ per affected clover. The neutral inverse between the two time slices at each of the three lags has spatial operator norm at most $6a^{t-1}$ and preserves the constant spatial mode. In a row term with just one changed endpoint, the other endpoint is constant, so the spatial mean costs at most $C B^2 a^{t-1}$ times the number of changed sites on the slice divided by $N^3$. With both endpoints changed, Cauchy–Schwarz costs the same factor times the geometric mean of the two counts divided by $N^3$. This mean is at most half their sum. Averaging all $N$ origins bounds each row change by $CB^2a^{t-1}l_i/V$. Every lifted row is bounded by $CB^2a^{t-1}$. Bilinearity of the symmetrized pair gives
$$
 |P-P_0|\le C_m |P_0|(l_1+l_2)/V.                                          \tag{6}
$$

A six-face connected closed dual surface bounds one elementary three-cube. Indeed a cut through an occupied face perpendicular to one of its axes meets a nonempty even edge cycle of length at least four. A second occupied slab in that direction would cost four more faces. At either end of the single occupied slab the boundary cycle needs at least one cap, leaving exactly four sides. Its length-four cycle is a square and the two caps fill it. These surfaces are precisely the $4V$ elementary link flips in one history. Each flip reverses two plaquettes of one occupied flux plane. In that plane the spatial-time mean of the clover changes by $-4B/V$, since each of the two reversed plaquettes counts four times with clover weight $1/4$. At each of the three separated lags the source and sink deviations cannot both be supported by that same flip. The sum of the two linear terms in the affected equal-plane row is therefore $-8/V$ times that row. The other plane is unchanged. A term with just one altered clover against a constant other plane still selects the zero spatial mode, where the mixed traces vanish. Since $P$ pairs the electric mixing row with the magnetic part of the supercurrent, exchange symmetrization then gives **exactly** $P-P_0=-4P_0/V$ on each of the $8V$ single-flip pair configurations. Their individual odds against the empty configuration are $N^{-8(4+2\cos\theta)}$.

For clarity, the sum of relative weights of connected components of size $k$, in either history, is at most $(12V/80)(80N^{-8\cos\theta})^k$. Weighting this bound by $k^2$ and summing from $k=7$ gives $O(VN^{-56})$, since $(1-\cos\theta)\log N=O((\log N)/V)$. The contribution of collections of two or more components to the second moment of $l_1+l_2$ is $O((VN^{-48})^2)$ by the exponential series for unrestricted collections, marking one component twice or two components once. The empty probability tends to one, and $\mathbb E_s(l_1+l_2)=O(VN^{-48})$. Using (6), the squared mean shift is $O_m(P_0^2 N^{-96})$ and the second moment of the shift is led by the $8V$ single flips. Consequently
$$
 \lim_{N\to\infty} N^{52}\frac{\operatorname{Var}_s(P)}{\mathbb E_s P^2}
 =128 .
$$
This is also the limiting coefficient of the orbit-independent lower bound (4) multiplied by $N^{52}$.

For averaging just the temporal layers on this same representative, only the signs of the $01$ electric layer affect the readings. The first nontrivial even pattern reverses two layers in one history, with relative weight $e^{-4sN^3\cos\theta}$. For all but $O(N)$ of the $\binom N2$ pairs, the two affected clover regions miss their translates at $t,t\pm1$. Each of the three autocorrelations is then $B^2(1-8/N)$, giving $P-P_0=-4P_0/N$ after exchange. In the other pairs (6) gives $|P-P_0|\le 2C_m P_0/N$. The total relative weight of patterns with four or more flipped layers across both histories is $O(N^4 e^{-8sN^3\cos\theta})$ by the binomial expansion. The empty probability tends to one, the squared mean shift is negligible on this scale, and $sN^3(1-\cos\theta)\to0$. Counting the two histories gives
$$
 \lim_{N\to\infty} e^{4sN^3}\,
 \frac{\operatorname{Var}_s(P\mid\text{layer orbit})}
      {\mathbb E_s(P^2\mid\text{layer orbit})}=16 .
$$

The fractions removed from the absolute weight and from the second moment have different rates on the same orbit. A negative $P$ requires $l_1+l_2\ge V/C_m$ by (6). There are at most $2^{12V}$ defect sets in the pair, each with relative weight at most $N^{-8(l_1+l_2)\cos\theta}$. Since the empty weight is one, the negative probability is at most $e^{-c_m V\log N}$ eventually. Also $|P|\le C'_m P_0$ and $\mathbb E_s|P|\ge P_0/2$ eventually. Conversely the uniform center mean is zero and the largest to smallest full-center weight ratio is at most $e^{24sV}$. For sufficiently large admitted periods this proves
$$
 \frac{2}{1+e^{24sV}}\ \le\
 1-\frac{|\mathbb E_s P|}{\mathbb E_s|P|}\ \le\ e^{-c'_m V\log N}.
$$
A specific negative reading sharpens the lower bound here. In both histories reverse a consecutive block of $k$ electric layers, where $k$ is the smallest even integer above $N/4$. The block has even sign parity. If $\epsilon_h$ is its face sign, the clover multiplier $(\epsilon_h+\epsilon_{h-1})/2$ equals $1-w_h$, with $w$ supported on $k+1$ layers and of sum $2k$. For large $N$ this support misses each translate by $t-1,t,t+1$. All three electric correlations are exactly $B^2(1-4k/N)$ while the magnetic clover stays constant. Thus $P=(1-4k/N)P_0\le-P_0/N$. Each history has $kN^3$ reversed faces. The probability of this particular pair of defect sets is the empty probability times $e^{-4s\cos\theta\,kN^3}$. The relative absolute-weight loss is therefore at least $c_m N^{-1}\exp[-sV\cos\theta(1+8/N)]$ eventually. The field has a positive center-averaged numerator at the negative mass. Its center orbit fixes the adjoint links; the physical sign requires integration over those links.

## Cutoff dependence of the variance removed

The size of the variance removed can also be bounded in the unrestricted integral as the cutoff varies. Put $V=N^4$ and let $F=xP+y\widehat\delta$, $x^2+y^2=1$, denote the translation-averaged, exchange-symmetrized **undivided** pair polynomial. Write $\rho=\exp[-s(E_1+E_2)]$ for the two original Wilson factors relative to product Haar probability, with $E_i$ the unscaled plaquette action of history $i$. At $s=4\log N$ or $2\log N$, and $\lvert m\rvert\le1/2592$, there is a constant $C$ independent of period, mass and contrast such that
$$
 e^{-CV}s^{-9V}\ \le\
 \int \rho\,|F-\mathbb E_s(F\mid\text{layer orbit})|^2\,dU_1\,dU_2
 \ \le\ e^{CV}s^{-9V} .                                                    \tag{7}
$$
Here $\mathbb E_s$ uses the Wilson probability at stiffness $s$. Indeed, the [absolute contrast pressure estimate][pressure] and Cauchy–Schwarz give
$$
 \int \rho F^2\,dU_1\,dU_2
 \ \ge\ \frac{(\int\rho |F|\,dU_1\,dU_2)^2}{\int\rho\,dU_1\,dU_2}
 \ \ge\ e^{-CV}s^{-9V}.
$$
The cap-uniform cofactor bound and the pure Wilson pressure give the matching upper bound. Integrating (5) loses at most $O(sN^3+\log N)$ in the logarithm. In particular the logarithm of the removed fraction divided by $V$ tends to zero uniformly over the whole bare cap and all unit contrasts. The finite-period fractions may tend to zero.

## Six cluster fields at the lower cap mass

At $m=-1/2592$ and $\beta=4\log N$, six saved RHMC checkpoints gave the following lower bounds on the least temporal layer mean $N^{-3}\sum_{\boldsymbol x\;\mathrm{spatial\ sites}}q_{0j}(h,\boldsymbol x)$, simultaneously for all three orientations and all source times.

| Period | Cold seed | Lower bound | Hot seed | Lower bound | Trajectory |
|---:|---:|---:|---:|---:|---:|
| 36 | 209969 | $9425/10000$ | 210225 | $9420/10000$ | 48 |
| 42 | 411505 | $9448/10000$ | 412273 | $9442/10000$ | 32 |
| 48 | 213041 | $9466/10000$ | 213297 | $9461/10000$ | 32 |

The [field reader][measure] rounds each stored quaternion coordinate to the nearest multiple of $1/4096$. The exact rounded norm lies between $1-2/4096$ and $1+2/4096$. Each normalized input link differs from the rounded vector by at most $4/4096$. Integer quaternion products and outward rounding to $1/65536$ then give absolute error at most $4(4/4096)(1+2/4096)^3+1/65536<1/250$ per face. The all-face sum also reproduces each original HiRep plaquette header within this bound. The [six cluster records][fields] include the field hashes, 756 integer layer sums, job IDs and Slurm exits.

On these representatives every layer field exceeds $(15/16)\beta N^3$. A nontrivial even pattern in one orientation flips at least two layers. Relative to the all-positive pattern, a set of $k$ negative layers weighs at most $v^k$, with $v=\exp[-2(15/16)\beta N^3]$. Summing over pairs of flipped layers bounds the weight by $\binom N2v^2(1+v)^{N-2}$. The last factor is below 2 since $v=N^{-15N^3/2}$ and $N\ge36$. Summing over three orientations gives
$$
 \Pr(\text{any negative temporal layer sign}\mid\text{layer orbit})
 <3N^{2-15N^3}.
$$
Thus a strict reduction in the full gauge integral is compatible with extremely small corrections on each of these six measured histories. The inequality concerns the temporal-layer subgroup. Local fundamental link signs have their own conditional distribution.

For all fundamental link signs, their negative face products form closed dual surfaces. Write $h$ for a lower bound on the average of the two cheapest faces of every elementary cube. Each occupied cube has even parity, hence its occupied faces have average at least $h$. Each occupied face is counted four times, giving Wilson relative weight at most $N^{-8h l}$ for a surface of $l$ faces. The [closed-surface count][surface] bounds the number of connected components of size $l$ by $6N^4 80^{l-1}$ with $l\ge6$. For $80N^{-8h}<q<1$, summing connected weights gives $A=(6N^4/80)q^6/(1-q)$. Summing unordered collections and retaining the empty surface in the denominator bounds the probability of any defect by $e^A-1\le A/(1-A)$ if $A<1$. Dropping the exactness constraint in this **upper** sum includes winding surfaces.

The second scan used the same field digests and reproduced every layer sum. Subtracting $1/250$ from the measured cube-pair mean accounts for the face normalization and outward rounding. At periods $36,42,48$, respectively, the integer pair sums on cold starts were $73422,71765,75733$ in units of $1/65536$. The resulting probabilities of any defect under the full center law are strictly below $103/10^{27},303/10^{28},574/10^{32}$. The corresponding hot pair sums were $7712,19211,19573$. This cube estimate alone gives no upper bound below one on those three fields. Seed 209969 is the period-36 production checkpoint. The [mass-root neighborhoods](ward_translation_variance.md) use the separate eight-sweep field of seed 16000320.

On each hot field apply the [cube transfer][transfer] to the integer face prices. On one cube let $u\le v$ be its two cheapest prices. Add $\lfloor(v-u)/2\rfloor$ to a cheapest face and subtract the same integer from each other face. A tie transfers zero. An even occupied subset containing the cheapest face contains at least one other face, so its total change is nonpositive. For each face add the sum of its four incident-cube changes divided by four, rounded toward minus infinity. The sum over every closed surface can only decrease. After sixteen steps the least resulting price divided by $65536$, less $1/250$, supplies $h$ for the preceding surface estimate. The subtraction is required only once because the transfer inequality holds for the integer prices themselves.

Conversely, flipping one link realizes its six incident faces. If their least integer sum over all links is $L$, their true sum on that link is at most $L/65536+6/250$. Its weight relative to the empty defect set is at least $w=N^{-8(L/65536+6/250)}$. The total relative weight of all nonempty sets is at least $w$, giving probability at least $w/(1+w)$. The following strict bounds use the full center law conditioned on the corresponding production adjoint field.

| Hot period | Least price at step 16 | Least six-face sum $L$ | Lower probability | Upper probability |
|---:|---:|---:|---:|---:|
| 36 | 36169 | 217048 | $2/10^{42}$ | $41/10^{26}$ |
| 42 | 40031 | 240627 | $1/10^{48}$ | $34/10^{32}$ |
| 48 | 40011 | 240367 | $2/10^{50}$ | $13/10^{33}$ |

The limiting constant price for the recorded integers cannot exceed $L/6$ since the six-face surface is realizable. On these fields the step-16 lower price is within $74/65536$ of this obstruction in half-trace units. The physical average over adjoint fields still requires its own sign estimate.

## A cancellation at bounded Wilson action

Keep the magnetic flux. Set one temporal link at a fixed spatial site on each of time bonds $0,t$ to $\exp(i\sigma_3\pi/2)$, in the diagonal Cartan convention of the flux construction. Start with trivial temporal links. Each changed link has six incident electric plaquettes, all traceless. Their supports are disjoint, and the magnetic plaquettes are unchanged. The action is
$$
 E=12+V[1-\cos(2\pi/N^2)]<12+2\pi^2 .
$$
The two individual temporal-link center flips are now independent and preserve the Wilson density on every lift. Every nonzero electric leaf uses one changed link. At the separated lags an electric pair uses both, so all singleton and pair terms average to zero. The complete undivided mixing row vanishes after the exact center sum for every bare mass. This last assertion uses the adjoint cofactor directly and needs no spectral floor on the localized field.

Run `python3 -IB check_ward_temporal_center.py`. The [rational verifier][check] evaluates parity characters against direct tilted counting and reconstructs (2) and (3) from the original spin traces. The preceding separation argument covers all periods. OpenAI Codex internal reviewer `scope_review` independently checked the trace-matched fields, cyclic overlaps, localized action and parity cancellation.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/ca41ac4d649f4bb92e753cecf2499c3f1bd268f7
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean#L158-L171
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
[flux]: ward_matched_flux_orbits.md
[mag]: full_time_rank_one.md
[check]: check_ward_temporal_center.py

[measure]: measure_ward_temporal_center.py
[fields]: ward_temporal_center_fields.json.xz
[pressure]: absolute_ward_contrast_pressure.md#the-full-bare-mass-cap
[fluxgap]: ward_flux_vacuum_matching.md
[transfer]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/center_lift_check.cpp
[surface]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/center_lifts.md
