# Separated bare fine sources at every funded prefix

Independent AI scope review by OpenAI Codex.

Fix the physical period of the October Wilson family. Its fine side $N$ and stiffness $\beta$ obey $\log N=O(\beta)$ and $\beta=O(\log N)$. Keep the real mass $m\ge-b_0/\beta$, with $0\le b_0<2/x$ and $\log(x/56^{1/6})=1-1/x$, $x>2$. Use the bare Wilson–Majorana vacuum, or any actual funded prefix with its sampled odd ratios, the final gauge field integrated and the terminal fermion set to zero. All constants below allow a fixed strict margin. [Mass endpoint][forest] · [Funded law and normalization][funded]

### Terminal precision and rectangle flags

At a fixed nonempty sampled history the unperturbed fine precision is
$$
 D=D_W(m)+L^{-1}Q_L^*c_L^{-1}Q_L .
$$
Here $L$ is the product of the sampled factors and $c_L$ is the prescribed terminal contact. Each row of $Q_L$ uses its own centered fine cell of side $L$; the inverse contact is site diagonal at the terminal level. Thus the terminal penalty commutes with every weight constant per terminal cell, even when its color coefficients depend on other sampled links. The common positive determinant $\det(c_L)^{1/2}$ is included throughout the history integral. In the bare case the penalty and this factor are absent, and terminal cells in the bounds below are fine sites. [Terminal geometry and contact][terminal]

Choose $b_0<u<2/x$ and fixed $\theta>0$ with $h_0=(1-\theta)u-b_0>0$. Put $d=u/\beta$, $h'=h_0/\beta$. Add the scalar mass $d$ on every fine site of each bad Neumann rectangle. Its bad flag depends only on its internal fine links. Denote the resulting projection by $P$, the auxiliary precision by $D_a=D+dP$, and its positive charge-normalized body by $P_a$. The [forced forest comparison][funded] gives $\operatorname{Re}D_a\ge\theta W+h'I$, where $W=\operatorname{Re}D_W(0)$, and probability at most $e^{-c_bv}$ for a prescribed bad rectangle of $v$ sites under the positive adaptive auxiliary law, uniformly over the held exterior and sampling randomness. Rectangles have volumes between fixed positive multiples of $\beta^2$, uniformly in the prefix. Their disjoint internal flags allow multiplication of the individual bounds by successive conditioning.

### Analytic interpolation at one history

Fix $2j$ unit rows, split in odd numbers between two regions at periodic terminal-cell graph distance $r$. A row supported on $s_i$ fine sites has weight $w_i=C\min(\sqrt\beta,s_i^{1/4})$. For $\mathcal H=\theta W+h'I/2$ the [heat estimate][heat] gives
$$
 \|P_{s_i}\mathcal H^{-1}P_{s_i}\|\le w_i^2
$$
for any support of that cardinality, where $P_{s_i}$ denotes its projection. This applies to the Hermitian adjoint of the row and to its transpose after the site-local unitary spin charge $C_f^{-1}$. The zero mode is covered since $h'N^2\ge1$ eventually.

For complex $\zeta$ put $D_\zeta=D_a-\zeta dP$. The raw source coefficient of $C_fD_\zeta$, divided by the fixed auxiliary body and with the usual common charge normalization, is a scalar polynomial $p(\zeta)$. All rows, flags and contacts are held fixed in this polynomial. Skewness uses the transpose for complex $\zeta$. The identity includes zeros of $C_fD_\zeta$.

There are $M=6\operatorname{tr}_{\rm sites}P$ elementary charge pairs. At $|\zeta|\le2$, expanding the extra onsite mass about $D_a$ and bounding each Wick Pfaffian by the contracted exterior norms of its rows gives
$$
 |p(\zeta)|\le(1+2Cd)^M\prod_{i=1}^{2j}w_i .
$$
Indeed $D_a^{-1}=\mathcal H^{-1/2}T\mathcal H^{-1/2}$ with $\|T\|\le1$, and both rows in each new pair cost a volume-independent constant. This is a finite polynomial estimate, valid even where the interpolated precision is singular. The same bound without source rows, with $2$ replaced by $|\zeta|$, bounds its vacuum ratio.

Take $\rho=h_0/(4u)<1/4$ and $\alpha=\log(1+h'/32)$. On $|\zeta|\le\rho$, $\operatorname{Re}D_\zeta\ge\theta W+3h'I/4$. Weight by $V=e^{\alpha\min(\operatorname{dist}(\cdot,S),r)}$, where $S$ is the first region in terminal-cell coordinates. The weight is one on all first-region rows and $e^{\alpha r}$ on every second-region row. Conjugation by either $V$ or $V^{-1}$ changes only eight fine Wilson hops, in norm by at most $8(e^\alpha-1)=h'/4$. Both conjugated and original inverses factor through $\mathcal H^{-1/2}$ on both sides with a middle contraction. Hence the matrix $B$ obtained by compressing $D_\zeta^{-1}C_f^{-1}$ to the source rows obeys
$$
 |B_{ij}|\le w_iw_j e^{-\alpha r}\quad(i,j\ \text{in opposite groups}).
$$
For the ordering $i\in S$, $j$ in the second region, use $(V^{-1}D_\zeta V)^{-1}=V^{-1}D_\zeta^{-1}V$. The charge preserves each supporting site. Conjugation is used for the scalar crossing estimate; the original $B$ is the skew matrix in the Pfaffian.

Multiply the two off-diagonal group blocks of $B$ by $t\in[0,1]$, writing the result as $B(t)$. For the diagonal signs $J$ distinguishing the two groups,
$$
 B(t)=\tfrac{1+t}{2}B+\tfrac{1-t}{2}JBJ.
$$
Both diagonal blocks at $t=0$ have odd size, so $\operatorname{Pf}B(0)=0$. Factor $B(t)$ through the direct sum of two copies of the smoothed contraction for $B$. Each left and right row is duplicated with coefficients $\sqrt{(1+t)/2}$ and its signed $\sqrt{(1-t)/2}$, leaving each row norm unchanged. The determinant estimate on the two exterior row lists gives $|\operatorname{Pf}B(t)_{\widehat i\widehat j}|\le\prod_{\ell\ne i,j}w_\ell$. This proof permits independent row choices without orthogonality. Differentiating the Pfaffian polynomial and integrating $t$ introduces at most $j^2$ cross terms, hence
$$
 |\operatorname{Pf}B|\le j^2 e^{-\alpha r}\prod_i w_i .
$$
Multiplication by the inner-circle vacuum ratio and Hadamard's three-circle inequality at radii $\rho,1,2$ give
$$
 |p(1)|\le j^{2\omega}(1+2Cd)^M e^{-\omega\alpha r}\prod_i w_i,\qquad
 \omega=\frac{\log2}{\log(2/\rho)}.
$$
An identically zero polynomial satisfies the same inequality. For sufficiently large $\beta$, $\omega\alpha\ge\omega h_0/(64\beta)$; this rate is independent of the prefix and of $j$. The order factor can be absorbed into $C^j$.

By the joint bad-rectangle bounds,
$$
 \mathbb E_a(1+2Cd)^M
 \le\exp\!\left(\sum_{\substack{B\\\mathrm{Neumann\ rectangles}}}
 [(1+2Cd)^{6v_B}-1]e^{-c_b v_B}\right)
 \le1+C'e^{-c'\beta^2}.
$$
The exponent contributed by the extra mass shift per rectangle is $O(dv_B)$, smaller than $c_b v_B/2$ at large cutoff; $\log N=O(\beta)$ absorbs the number of rectangles. The ratio of original to auxiliary signed partition is at least $1-C'e^{-c'\beta^2}$ by the [absolute comparison of oriented bodies][funded]. Thus the signed-normalized integral of the absolute raw coefficient is bounded by $C^j e^{-cr/\beta}\prod_i w_i$. The bound holds also for gauge-dependent rows that satisfy the stated support and unit norm requirements at each history. No independence of those choices from the sampled gauge field enters the pointwise polynomial proof.

### Local complex mass and derivatives

Add complex scalar masses $v_x$ on fine sites, keeping the contact and weights fixed. For $\|v\|_1=\sum_{x\,\mathrm{fine\ sites}}|v_x|$ the singleton heat bound gives
$$
 \|\mathcal H^{-1/2}|v|\mathcal H^{-1/2}\|
 \le\sum_{x\,\mathrm{fine\ sites}}|v_x|\,\|P_x\mathcal H^{-1}P_x\|
 \le C\|v\|_1 .
$$
This diagonal perturbation commutes with $V$. Both conjugated and original matrices retain Hermitian part at least $\mathcal H/2$ on the inner circle if $C\|v\|_1\le1/2$. The extra factor two on inverse contractions contributes only $C^j$ to the row estimate. For the inner vacuum and outer source estimates, at a bad site the combined change is $v_x-\zeta d$. Its charge-pair factor satisfies
$$
 1+C|v_x-\zeta d|\le(1+C|v_x|)(1+C|\zeta|d).
$$
All local masses together therefore cost at most $\prod_x(1+C|v_x|)^6\le e^{6C\|v\|_1}$ even when sites overlap flagged rectangles. The same three-circle exponent and signed-normalized absolute-integral majorant follow.

For the complex normalized expectation itself, hold the source rows and any bounded gauge mark independent of $v$. The finite-volume integrated numerator and partition $Z(v)$ are polynomials in these masses. Expanding the latter around the original real theory in onsite charge pairs and using the previously proved all-order signed-normalized absolute source estimate gives
$$
 |Z(v)/Z(0)-1|\le e^{C'\|v\|_1}-1 .
$$
Choose a cutoff-independent radius $\epsilon_0>0$ where this is below $1/2$ and the preceding accretivity condition holds. The integrated normalized correlator is holomorphic and bounded by $C^j e^{-cr/\beta}\prod_iw_i$ on that ball. This is a holomorphy statement for the complex ratio; its absolute-integral estimate is a majorant. For $p$ nonzero directions $v_1,\ldots,v_p$, take the Cauchy polydisc of radii $\epsilon_0/(4p\|v_i\|_1)$ around any base point with $\|v\|_1\le\epsilon_0/2$. Since $p^p\le e^p p!$, the mixed derivative retains the same spatial exponent and costs at most $p!C^p\prod_i\|v_i\|_1$. If a direction vanishes the derivative is zero. A uniform fine mass in one direction has $\ell^1$ norm $N^4$, giving $(N^4)^p$ for $p$ unscaled constant-mass derivatives.

### Local fine sources at fixed physical separation, even within a terminal cell

Keep the unperturbed real mass and assume the two source regions have fine-site graph distance at least $\sigma N$, with fixed $\sigma>0$. For this paragraph the number of rows and the number of fine sites supporting each row are bounded independently of $N$. On the event of no bad rectangles, put $D_f=D_W(m)$. Dropping the terminal factors in the deterministic forest form gives $\operatorname{Re}D_f\ge\theta W+h'I$. For a unit spin-color source $e_x$ at a single site, use the fine-site weight $V_y=e^{\alpha d_{\rm fine}(x,y)}$. The conjugated bare precision and conjugated bare adjoint keep Hermitian part at least $\mathcal H$, with the same $\alpha$ as above. The singleton bound $\|\mathcal H^{-1/2}e_x\|\le C$ and $\|\mathcal H^{-1/2}\|\le C\sqrt{\beta}$ therefore give
$$
 \|VD_f^{-1}e_x\|_2+\|V(D_f^*)^{-1}e_x\|_2\le C\sqrt{\beta}.
$$
The sum of $V_y^{-2}$ over fine sites is at most $C\beta^4$ by four-dimensional ball growth and $\alpha\ge c/\beta$. Cauchy–Schwarz yields
$$
 \sum_{y\,\mathrm{fine\ sites}}\|(D_f^{-1}e_x)(y)\|
 +\sum_{y\,\mathrm{fine\ sites}}\|((D_f^*)^{-1}e_x)(y)\|\le C\beta^{5/2}.
$$
Individual endpoint blocks also satisfy $C e^{-c d_{\rm fine}/\beta}$ by applying the two singleton weights on the weighted inverse. The estimates extend to rows on $s$ sites by a factor $\sqrt s$ in the column bound, and to their transpose after the unitary site-local charge.

For a nonempty prefix write $U_L=L^{-1/2}c_L^{-1/2}Q_L$. Each fixed fine site belongs to a unique chain of centered parent cells and each step at factor $\ell_i$ has row coefficient of norm at most $\ell_i^{-2}$. Thus its single coefficient in $Q_L$ is at most $L^{-2}$. Since $c_L\ge I/\ell$ for the last factor $\ell$, the map $U_L$ takes the sum of fine-site norms to terminal $\ell^2$ norm with bound $\sqrt{\ell/L}\,L^{-2}$. The Woodbury identity gives
$$
 D^{-1}=D_f^{-1}-D_f^{-1}U_L^*
 (I+U_LD_f^{-1}U_L^*)^{-1}U_LD_f^{-1}.
$$
The middle inverse is a contraction: $\operatorname{Re}D_f^{-1}\ge0$. The correction between two unit endpoint rows supported on $s_i,s_j$ fine sites is consequently bounded by $C\beta^5(\ell/L)L^{-4}\sqrt{s_i s_j}$. The left endpoint uses the adjoint inverse, and the sitewise charge at the right endpoint preserves support and norm.

Two sites in terminal cells at graph distance $r$ have fine distance at most $Lr+4(L-1)$. If $L\le N/(A\beta^2)$ for a sufficiently large fixed $A$, then $r\ge\sigma A\beta^2-4$, and the no-flag terminal-cell estimate is at most $C N^{-5}$ by $\log N=O(\beta)$. If $L>N/(A\beta^2)$, the bare term is exponentially small in $N/\beta$ and the correction is bounded by $C\beta^{13}N^{-4}$ using $\ell/L\le1$. On the event of any flag the absolute raw coefficient divided by the adaptive body is at most $(1+Cd)^M\prod_iw_i$. Its integral is bounded by $Ce^{-c\beta^2}$ times the auxiliary partition: the union probability and $\mathbb E_a[(1+Cd)^M-1]$ obey that bound separately. The signed normalization is uniformly comparable. Therefore every such separated local two-gluino coefficient in the bare theory and every funded prefix is bounded by $C\beta^{13}N^{-4}$. This also implies the coarser $C\beta^{16}N^{-4}$ estimate obtained by summing the pointwise endpoint kernel alone. For fixed higher odd/odd orders the Pfaffian interpolation uses the same crossing estimate and bounded remaining local row costs.

For a physical Ward term the bounded gauge clovers can be included in the local source rows or as a bounded gauge multiplier. A sum over one entire spatial sink time slice costs at most $N^3$. With the actual fixed four-origin average and bounded lattice finite-difference coefficients this gives $C\beta^{13}/N$ for the unrescaled lattice amplitudes at fixed positive physical time separation. Continuum conversions or additional volume factors have to be applied explicitly. The physical Ward sign bracket, a lower bound for its denominator and the location of the tuning mass remain separate questions.

[forest]: correlated_forest_mass.md
[funded]: funded_forest_mass_window.md
[terminal]: funded_october_clamped_sources.md
[heat]: funded_spatial_row_heat_review.md
