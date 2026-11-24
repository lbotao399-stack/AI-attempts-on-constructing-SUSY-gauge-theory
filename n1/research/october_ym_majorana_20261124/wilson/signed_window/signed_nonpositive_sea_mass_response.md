# A gauge-invariant open-line mass response at zero and negative sea mass

On the original signed thermal Wilson lattice take $g^2=K/\log N$. Let $m_N/g^2\to\tau$ be bounded and $-d_0/2\le m_N\le1/2592$ in the [signed microscopic window](sign.md). In particular one may take $m_N=0$ identically or a fixed sufficiently small negative multiple of $g^2$. Both source rows below use **the original dynamical sea gluino**. For a positive integer $R$ place one row at sites $jR e_1$, $0\le j\le3$, and the other at $(5+k)R e_1$, $0\le k\le3$. In each row the coefficients are $c_j=(-1)^j\binom3j$. Carry each original adjoint color to the origin by the straight spatial links on this axis. Denote by $L_N(m,R)$ the spin and adjoint-color trace divided by $12$ of their original ordered two-field expectation, using the barred-row convention $\langle\lambda\bar\lambda\rangle=G$ at an invertible background. Thus every pair contributes its actual straight Wilson-line propagator with separation $(5+k-j)R$, weighted by $c_k c_j$. Complementary minors define the signed numerator at all backgrounds. Let $L_{\rm flat}$ use the infinite Wilson propagator with the same two rows.

There is $L_N'\to\infty$, $L_N'\le\sqrt N$, such that for every $R=R_N\to\infty$ with $R\le L_N'$,

$$
 \frac{L_N(m_N,R)-L_{\rm flat}(0,R)}
      {g^2\,\partial_m L_{\rm flat}(0,R)}\longrightarrow\tau+c_W,
 \qquad
 c_W=2\int_{[-\pi,\pi]^4}\left[\frac1{2W(p)}+\frac2{D(p)}\right]
                                      \frac{d^4p}{(2\pi)^4} .        \tag{1}
$$

The symbols $W,D$ are the original free Wilson scalar term and squared singular value at zero mass. The separation $R/N$ tends to zero. The cancellation of the response at $\tau=-c_W$ would lie outside the proved negative-mass interval. The result measures the coefficient on the actual zero and small negative mass sea and uses a specified gauge-invariant fermion observable.

**Massless expansion at fixed $R$.** In the common ordered coordinate tree frame the transported rows are deterministic. Denote them by the finite row $f$ and column $h$, suppressing the bounded spin-color trace. Their first three scalar moments of degrees $0,1,2$ vanish separately. For the infinite flat inverse $G_0$, each of $fG_0$ and $G_0h$ therefore decays as $C_R(1+|y|)^{-6}$. Indeed their scalar Fourier multipliers supply a third fine difference at step $R$ along the chosen axis. Near zero momentum the original inverse symbol has order $-1$; multiplying it by $(e^{iRp_1}-1)^3$ gives order $2$ with all differentiated symbol bounds at fixed $R$. Dyadic Fourier summation gives the claimed decay in four dimensions. It holds also uniformly for flat $G_\delta$ with small positive mass $\delta$, since its differentiated inverse on nonzero shells satisfies the same bounds.

The positive good event is $H_0>d_0I$. There the actual inverse $G_U$ has a uniform numerical bound on every site matrix by [scalar heat domination](local_pfaffian_force.md). At every fixed pair of sites its good-event difference from the massless free inverse tends to zero in probability by the [two-sided comparison](two_sided_hopping_scale.md). Used here are moments in the normalized absolute vacuum, for which each rooted link chord at a site $y$ has $L^p$ bound $C_p g(1+|y|)$ on the centered coordinate patch. Appending one step to the ordered path and commuting it through the later segments fills at most $C(1+|y|)$ elementary faces. Their uniformly bounded divided moments and the fixed-set tree-gauge Maxwell limit are given by the [original plaquette law](rooted_plaquette_reflection.md). On any fixed finite set, the rooted fundamental logarithms divided by $g$ converge in moments to the tree-gauge Maxwell potential. The conversion from the absolute to signed normalization on the good event costs $1+O(\varepsilon)$ with $\varepsilon\le Ce^{-c_K(\log N)^2}$.

Take a smooth cutoff $\eta$ equal to one on a radius-$N/8$ ball around the origin and zero outside radius $N/4$, with fine-step differences bounded by $C/N$. Put $F=fG_0\eta$, $F'=\eta G_0 h$, $E=f-FD_U$, $E'=h-D_U F'$, on the finite torus with the thermal spin seam moved outside the patch. The two-sided identity reads exactly, for all sufficiently large $N$ at fixed $R$,

$$
                      fG_Uh=fG_0 h+E F'+E G_U E'.                   \tag{2}
$$

Writing $B=D_U-D_0$ in the patch, the two errors consist of $-FB$ and $-BF'$ plus cutoff commutators. Each commutator has counting $\ell^1$ norm $O_R(N^{-3})$, since its $O(N^4)$ entries cost $C_R N^{-7}$. Thus its contributions are $o(g^2)$ in (2) by the uniform entry bound on $G_U$. Divided by $g$, the sitewise $L^p$ norms of the remaining two error rows have summable envelope $C_{R,p}(1+|y|)^{-5}$, from the tree chord and $m_N=O(g^2)$. Consequently the term $E G_U E'/g^2$ converges in expectation to the Born term with the two linearized hopping factors and the free inverse between them. At a fixed pair of sites the divided endpoint variables have converging moments of every fixed order, and the good-event middle inverse is bounded and converges in probability to its flat value. Dominated summation applies to their products by the two summable envelopes. Arbitrary noncommuting spin-color order is retained in (2).

In $E F'$ the color trace makes the first link variation about the identity exactly zero. The quadratic variation divided by $g^2$ converges to its Maxwell expectation. Taylor's cubic remainder in each hop is bounded by $C\|X_e\|^3$, for $X_e$ its bounded fundamental logarithm. Multiplying by the two free row envelopes and summing bounds this remainder by $C_R g^3$. The diagonal part $m_N$ contributes $-m_N fG_0^2h$, precisely $m_N\partial_m L_{\rm flat}(0,R)$ after the normalized trace; the cutoff error in this convergent product is negligible. The original bad-event integral of each bounded row pair is at most $C\varepsilon/d_0$ in signed vacuum units by the [comass argument](sign.md), even if the original Pfaffian vanishes. All conversions remain $o(g^2)$. This proves existence, at each fixed $R$, of the complete original signed response to order $g^2$ with the two specified endpoint rows.

**Straight paths and a stationary gauge.** The gauge part of this coefficient equals the ordinary Gaussian second variation of the complete Wilson-line observable. To justify a change from the tree potential to the stationary midpoint Feynman-gauge potential, first give the *flat coefficient calculation* a positive auxiliary mass $\delta$, so its kernels decay exponentially. The gauge-invariant conditional observable includes the actual endpoint transports. At flat links its first variation vanishes by the color trace, so the full Hessian, including the transports, annihilates a gradient in either input. A compact cutoff on the gauge parameter may be removed by exponential decay. These are the finite-mass variations in the [unquenched axial calculation](improved_axial_one_loop_response.md). In tree gauge the original straight endpoint paths consist of tree edges and have zero variations. In the rooted expression the two differenced free row envelopes just proved are uniform as $\delta\downarrow0$. Between them, each unrestricted flat inverse entry is bounded by $C(1+|x-y|)^{-3}$ uniformly in $\delta$. The two linear hopping factors have at most linear growth per endpoint in fixed probability norms. Dominated convergence recovers the tree expression of (2). On the stationary side the same limit holds termwise at fixed endpoints: each single Wilson-line path is finite, the exchange self-energy is bounded by $C(1+|x|)^{-5}$ off its finite contacts, and two unrestricted inverse-line bounds convolve to $C(1+|x|)^{-2}$. Thus this auxiliary calculation changes no mass in the original signed gauge integral.

At a single straight-path pair of separation $r$ in lattice units the inverse-line tadpole and exchange subgraphs have constant insertion $c_W I$ at zero momentum by the [original Wilson vertices](../mass_root/taniguchi_mass.md). Their remaining position kernel between the two exterior propagators costs $C(1+r)^{-3}\log^2(2+r)$ by the zero-sum convolution estimate (6) of the [axial calculation](improved_axial_one_loop_response.md). Hence their trace is $c_W\partial_m\operatorname{tr}G_0$ plus that decaying error, with the same normalized spin-color trace. There are two further types of contributions. Both variations on the path alone cost at most $C r$ in total, since the free gluon covariance on a straight line decays as $C(1+|i-j|)^{-2}$ in its one-dimensional bond coordinates. The same bound includes the second derivative of a single link. The spin scalar multiplying it is $O((1+r)^{-6})$ by the [scalar Wilson difference identity](axial_displacement_review.md). If one variation hits the path and the other the fermion line, sum first over the unconstrained hop at $y$. For a given path bond at $z$, in coordinates with endpoints $0,x$,

$$
 \sum_{y\;\mathrm{sites}}\frac{1}{(1+|y|)^3(1+|x-y|)^3(1+|y-z|)^2}
 \le\frac{C}{(1+r)^3}\left[\frac1{1+|z|}+\frac1{1+|x-z|}\right].
$$

This follows by splitting the two exponent-three factors according to the nearer endpoint and convolving one with the exponent-two factor in four dimensions. Summing over the straight line costs only $C(1+r)^{-3}\log(2+r)$. These estimates include all endpoint shifts and both oriented link factors. Every actual pair in the two external rows has separation between $2R$ and $8R$, so the sum of their gauge-coefficient remainders is $O(R^{-3}\log^2R)$.

Finally the scalar part of $\partial_m G_m|_{0}$ has leading symbol $|p|^{-2}$; its remainder has order zero near the origin with the differentiated symbol bounds. Therefore

$$
 \partial_m L_{\rm flat}(0,R)=\frac1{4\pi^2R^2}
     \sum_{\substack{0\le j,k\le3\\\mathrm{stencil\ positions}}}
                 \frac{c_k c_j}{(5+k-j)^2}+O(R^{-4})
           =-\frac{481}{62720\pi^2 R^2}+O(R^{-4}).
$$

The finite sum is nonzero, so all the preceding gauge remainders are negligible in (1). At each fixed finite collection of radii the signed, $g^{-2}$-scaled comparison following (2) converges. Choose successive thresholds $N_j\ge j^2$ to make those errors through radius $j$ less than $j^{-4}$, including the convergence $m_N/g^2\to\tau$. Their inverse thresholds give the asserted common window after division by the displayed mass derivative. No expansion of a gauge-wise inverse at a noninvertible negative-mass background was used.

## A negative interacting zero strictly beyond the accretive mass window

For this same physical transported gluino pair define its subtracted measured mass by $[L_N(m,R)-L_{\rm flat}(0,R)]/\partial_m L_{\rm flat}(0,R)$. There is a common $L_N'\to\infty$ on which this measured mass has a real zero satisfying

$$
                    -1/R<m_N<-d_0/2,\qquad Rm_N\longrightarrow0
$$

for every diverging integer radius $R\le L_N'$. Every mass in the excluded closed interval $[-d_0/2,0]$ has strictly positive measured mass eventually, on that same window. The zero remains in the domain of original positive **thermal transfer** and of its same-slice normalized source bounds.

Indeed at each fixed $R$ the preceding scaled estimate, after retaining $(m/g^2)\partial_m L_{\rm flat}(0,R)$ instead of its limiting term, is uniform for $-d_0/2\le m\le0$. Otherwise the bounded coefficients $m/g^2$ would have a convergent subsequence contradicting the just-proved fixed-$R$ expansion on that subsequence. Select thresholds for all these mass intervals through radius $j$ before taking their inverse. The measured mass divided by $g^2$ is therefore $m/g^2+c_W+o(1)$ uniformly in the closed interval at all stated diverging radii. The explicit $d_0$ in the [signed-window theorem](sign.md) gives $d_0/(2g^2)<1/4$ since its $D(\beta)$ exceeds $1+6\beta$ and $\beta=4/g^2$. The [Wilson integrand bound](../mass_root/taniguchi_mass.md) gives $c_W\ge9/20$. Their difference is strictly positive.

To bracket the actual zero use the [complete equal-time theorem](signed_slice_gluino_hierarchy.md) and its [fixed-mass extension](fixed_negative_mass_pressure.md). At any fixed radius the source is a finite, spatially transported gauge singlet and the whole normalized integral converges to the flat value uniformly over a fixed compact mass interval around zero. Compactness gives uniformity by applying the convergent-mass version on every subsequence. Choose the same thresholds also to make the errors of this second comparison less than $j^{-6}$ through radius $j$. For $m=\sigma/R$, uniformly on $-1\le\sigma\le0$, the measured mass times $R$ converges to

$$
 \sigma\frac{\sum_{\substack{0\le j,k\le3\\\mathrm{stencil\ positions}}}
                       c_kc_j\Delta_{|\sigma|}(5+k-j)}
                 {\sum_{\substack{0\le j,k\le3\\\mathrm{stencil\ positions}}}
                       c_kc_j\Delta_{0}(5+k-j)}.
$$

Here $\Delta_{|\sigma|}$ is the continuum massive scalar Green function in the [separated source calculation](signed_singlet_axial_ward_zero.md). Its one-axis Fourier residue is the integral of $e^{-rE}/(2E)$ against three-dimensional momentum measure $d^3p/(2\pi)^3$, $E=(|p|^2+\sigma^2)^{1/2}$. The stencil sum of the exponentials is $e^{-5E}(1-e^{-E})^3(1-e^E)^3<0$ for $E>0$. The numerator sum and the denominator sum are thus strictly negative, with their ratio bounded below by a positive constant throughout this compact interval. At $m=-1/R$ the measured mass is negative, while at $m=-d_0/2$ it is positive. One can additionally require $L_N'\le g^{-1}$, still tending to infinity, which puts these endpoints in the stated order. Finite-cutoff reality and continuity follow from the Majorana spin conjugation, real color transports, polynomial cofactors and the positive thermal partition. The intermediate value theorem gives the root. Uniform convergence of the last display forces $Rm_N\to0$ for any root between the bracket endpoints.

All sixteen measured Wilson-line terms are individually same-slice gauge singlets. Their path lengths can grow with $R$ while their adjoint transports retain norm one. The two-row thermal source bound therefore stays uniform in volume, radius and mass near zero, also on the negative root itself. The signed compact background Pfaffian is retained there through the original transfer identity. This establishes locality and source control for the measured equal-time condition. Its equality to the renormalized mass from the full supersymmetry Ward identity at a fixed physical scale remains a separate question.
