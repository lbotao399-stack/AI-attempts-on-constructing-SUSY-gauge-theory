# From the regular intersection logarithm to a period sum

This is an analytic extension of Sprint23 for use with Sprint22. It keeps the cover of the **entire** connected term, including repeated unmarked activities. It also handles transport of a mixed entry already present in one component. Neither the finite gas inverse nor its logarithm is the physical vacuum divisor.

## 1. Statement at fixed output links

Use the common post-Wick roster of Integrand 214–291, with its enlarged supports and its actual intersections. Let $I$ be finite or countable on a finite lattice $V$, with nonempty $X_i\subset V$, anchor $o_i\in X_i$, and positive integral cover size $n_i$. Suppose
$$
 |X_i|\le v n_i,\qquad
 \#\{o_i:x\in X_i,\ n_i=k\}\le C_h(1+k)^4.
$$
For the geometric case see §4. Work in a commutative real or complex Banach algebra with a submultiplicative norm and unit of norm one. Use the even coefficient algebra, including the signs from ordering the original sources. For each index take the activity
$$
 a_i+\alpha p_i+\beta q_i+\alpha\beta b_i,\qquad
 \alpha^2=\beta^2=0.
$$
Here the commuting indeterminates track occurrence types. All actual parity signs belong in the coefficients. Assume coefficient norms already pay the desired radii and earlier losses.

For $\lambda>0,\ 0<u\le1,\ 4uv\le1$ put
$$
 H=1+2u,\quad K=1+u,\qquad
 g_c=\sup_o\sum_{o_i=o}\|c_i\|e^{(\lambda+3/2)n_i},\qquad
 h_c=\sup_x\sum_{x\in X_i}\|c_i\|e^{\lambda n_i} H^{|X_i|}
 \quad (c=a,p,q,b).
$$
Assume the $g_c$ are finite and $h_a\le u/16$. It suffices to have $300C_hg_a\le u/16$. Indeed $H^{|X_i|}\le e^{n_i/2}$, and summing one shell at a time gives $h_c\le 300C_hg_c$. The polynomial $P(k)=2k^4+16k^3+72k^2+208k+300$ satisfies $P(k)-P(k+1)/2=(1+k)^4$. Multiply by $e^{-k}$, use $e^{-1}\le1/2$, and telescope, as in Sprint23RootToHit. No maximizing anchor need work for two different shells.

Write $Z$ for the disjoint-support polynomial with the indicated activities, including the empty packing. Use the logarithm with zero constant term in the **activity variables**, defined below. In its mixed source coefficient $L_{12}$, keep separate every monomial in the individual activities, with repeated occurrences counted with multiplicity. Assign a monomial to the anchor of its unique $b$ or its unique $p$. For monomial $T$ let $c_T$ be its coefficient including activities and $w_T$ the sum of all its cover sizes with multiplicity.

**Proposition.** Every nonzero monomial has connected intersection graph. At each anchor,
$$
 \sum_{T:\ o(T)=o} e^{\lambda w_T}\|c_T\|
 \ \le\ g_b+\frac{16h_q}{u}g_p
 \ \le\ g_b+\frac{4800C_h}{u}g_pg_q.                         \tag{1}
$$
The corresponding single-source bounds are $g_p,g_q$. The coefficients sum to the exact mixed logarithmic insertion in Sprint23CommonLog. For every fixed set $D\subset V$ of excluded sites the mixed part of the logarithmic correction has weighted absolute cost at most
$$
 |D|\left(2h_b+\frac{128}{u}h_ph_q\right).                  \tag{2}
$$
The unmarked part costs at most $|D|h_a$. These are bounds on the combined exclusion by $D$, including a cluster that touches several members of a selected packing.

## 2. Absolute convergence and the anchor estimate

First truncate $I$ to a finite set. Give each occurrence type at each index its own commuting variable $z_{i,c}$, even if two entries have the same support. Write $Z_A$ for the gas restricted to $A\subset I$. For a monomial $z^m$ record $w(m)=\sum_{i,c}m_{i,c}n_i$. Use the algebra of series with norm
$$
 \|F\|_*=\sum_m e^{\lambda w(m)}\|F_m\|.
$$
Completeness follows by scaling each coordinate into ordinary $\ell^1$. The triangle inequality for convolution and additivity of $w$ give submultiplicativity. Evaluation at all ones is contractive. This is the multiplicity version of Sprint23SupportAlgebra. Each repeated occurrence pays its own cover cost.

For any activities $A_i$ in this algebra with $\sup_x\sum_{i:x\in X_i}\|A_i\|_* H^{|X_i|}\le u/8$, all restricted gases are units and
$$
 R_D(A)=Z_{\{i\in A:X_i\cap D=\varnothing\}}Z_A^{-1},
 \qquad \|R_D(A)\|_*\le K^{|D|}.
$$
Indeed delete the indices meeting $x$, leaving $A'$. If there is a hit, induction on roster size gives
$$
 Z_A=Z_{A'}\left(1+\sum_{i\in A:\ x\in X_i} A_i R_{X_i}(A')\right).
$$
The sum has norm at most $u/8$. Its unit perturbation has inverse of norm at most $(1-u/8)^{-1}\le K$ by the geometric series. This proves the unit assertion and the single-site estimate. For a general $D$, delete sites successively, skipping sites with no hits. The intervening ratios telescope, and the empty roster starts the induction. This is the one-background argument in Sprint23ConnectedExclusion.

In the formal power series ring set $L_A=\log Z_A$ by expansion at $Z_A(0)=1$. For $A_i=\sum_c z_{i,c}d_{i,c}$ one has
$$
 z_{i,c}\partial_{z_{i,c}} L_A=z_{i,c}d_{i,c}R_{X_i}(A)
 \quad(i\in A).                                             \tag{3}
$$
The identity follows by selecting the unique packing member $i$, which excludes itself since $X_i\ne\varnothing$. The inverse just constructed agrees coefficientwise with the formal inverse by uniqueness. Since (3) multiplies each coefficient by its nonnegative multiplicity, the absolute norm of the portion of $L_A$ touching any fixed site is bounded by
$$
 \sum_{i:\ x\in X_i}\sum_c e^{\lambda n_i}\|d_{i,c}\|K^{|X_i|}.
$$
Every nonconstant monomial touches a site. Summing this bound over finite $V$ proves absolute convergence of the logarithm without assuming $\|Z_A-1\|_*<1$. Its exponential equals $Z_A$ coefficientwise and in the Banach algebra.

For the $b$ part use (3) at zero marked background, with the factor $z_{i,b}b_i$ retained. Sum over $o_i=o$. The result costs at most $g_b$. For the $p,q$ part take the background $a_i z_{i,a}+tq_i z_{i,q}$ with $t=u/(16h_q)$ if $h_q>0$. Its site budget is at most $u/8$. The sum of norms of $z_{j,p}p_jR_{X_j}$ over $o_j=o$ is at most $g_p$, since $e^{\lambda n_j}K^{|X_j|}\le e^{(\lambda+3/2)n_j}$. Retain only monomials with exactly one $q$, and divide by $t$. Each has exactly one $p$, so no factorial or cancellation between partners is used. This gives (1). With no $q$ the same argument gives the single-source estimate. A zero hit norm forces all entries of that type to vanish by nonempty supports.

On forgetting the auxiliary variables and collecting the two labels, (3) and differentiation in the $q$ direction give exactly
$$
 L_{12}=\sum_j b_j R_{X_j}
 +\sum_{j,i}p_j q_i
   \left({\bf1}_{X_j\cap X_i=\varnothing}R_{X_j\cup X_i}
                  -R_{X_j}R_{X_i}\right),                          \tag{4}
$$
where the ratios now have unmarked background. Equivalently this is $Z_{12}/Z_0-Z_1 Z_2/Z_0^2$ for the same gas. In particular $j=i$ contributes the negative product. At no stage is a pointwise physical ket divided by a pairing.

## 3. Connectivity, exclusion and passage to the full roster

Set to zero all variables outside a specified monomial. If the intersection graph on its occurrences is disconnected, identical indices belong to the same component because they intersect themselves. Hence the surviving indices split into two nonempty groups with disjoint cross-supports. The restricted packing polynomial factors, so its formal logarithm adds. The mixed monomial joining the two groups has coefficient zero. This proves connectivity even for repeated indices and equal supports. One can equivalently project onto a prescribed set of active indices by inclusion and exclusion over its subsets. Such a projection alone would forget multiplicities.

For a fixed obstacle $D$, delete all variables at indices hitting $D$. The remaining logarithm is precisely that of the restricted gas. Its difference from the original logarithm is **minus** the subseries hitting $D$, counted once. In particular the restricted gas equals the full gas times the exponential of this difference. This identity operates in the regular gas before summing exceptional packings. Omit any direction of zero hit norm from coefficient extraction, since its coefficient then vanishes. Apply the site estimate after (3) with $d_{i,a}=a_i$ alone for the unmarked bound. With $a$ and $tb$, choose $t=u/(16h_b)$. A site costs at most $u/8$, so extracting degree one in $b$ costs at most $2h_b$. With $a,tp,t'q$ use $t=u/(32h_p)$ and $t'=u/(32h_q)$. The site budget is again at most $u/8$. Extracting one of each costs at most $u/(8tt')=128h_ph_q/u$. Sum over $x\in D$ to get (2). This last union bound can overcount only in the estimate. In the identity a cluster meeting two obstacles is removed once.

For countable $I$, the variables on every finite subroster have the same coefficients in all larger truncations, by setting the other variables to zero. The uniform absolute estimates on each finite set of monomials pass to the countable sum by exhaustion. In particular the logarithms at the scaled budgets converge in the weighted norm. The packing polynomials converge there too, by continuity of the exponential, or directly by the absolute disjoint-family bound. Their inverses converge by exponentiating the negatives of the logarithms. The unscaled marked formulas use only the indicated finite degrees and the unmarked inverse. Equations (1)–(4) therefore survive the limit. This argument concerns a fixed countable roster with consistent entries. An approximation that changes old integrated coefficients requires a convergence argument for those coefficients.

### Changing coefficients on an aligned roster

There is also a stability estimate when old coefficients vary. Align two inputs on a common set of indices with the same support, anchor, cover and occurrence data, extending by zeros where appropriate. Write primes for the second input and $\Delta c=c'-c$. Assume both unmarked hit norms are at most $u/16$. Let $\|\,\cdot\,\|_{\rm anc}$ be the supremum over anchors of the weighted sum on the left of (1), with differences taken **before** the norms. Then
$$
 \begin{aligned}
 \|L'_{12}-L_{12}\|_{\rm anc}
 &\le g_{\Delta b}
 +\frac{16}{u}\big(g_{\Delta p}h_q+g_{p'}h_{\Delta q}\big)\\
 &\quad+h_{\Delta a}\left(\frac{16}{u}g_{b'}
                 +\frac{1024}{u^2}g_{p'}h_{q'}\right).
 \end{aligned}                                                     \tag{5}
$$
First change the marked entries at fixed $a$. Linearity in $b$ and bilinearity in $p,q$ give the first line by (1). For the second line interpolate $a_\theta=a+\theta\Delta a$, $0\le\theta\le1$, keeping the primed marks. The unmarked hit bound holds throughout by convexity. Differentiate each coefficient by selecting a single occurrence of $\Delta a$ in place of an $a_\theta$. To estimate this selection introduce a fresh variable at each index for the difference, with the same cover. In the $b'$ term of (3) allow the extra direction budget $u/16$ by scaling $\Delta a$ by $u/(16h_{\Delta a})$, and extract degree one in this direction. In the $p'$ term allow $u/32$ each for $q'$ and $\Delta a$, extracting degree one in each. Undoing the two scales costs $1024h_{q'}h_{\Delta a}/u^2$. The unscaled distinguished factors cost $g_{b'}$ and $g_{p'}$ as before. Substitution of the difference variables back into their original coordinates preserves the weight and is contractive by the triangle inequality. This includes every possible position of a repeated occurrence. Integrate over $\theta$, first for finite sets of coefficients, and exhaust them. Zero directions are omitted.

For a single mark the same argument gives $g_{\Delta p}+16g_{p'}h_{\Delta a}/u$. For the unmarked logarithm the site estimate gives $2|V|h_{\Delta a}$ in the weighted norm, by extracting one direction of budget $u/16$. All bounds hold for any fixed deletion by restriction. Consequently convergence of the input coefficients in the indicated rooted norms suffices on an aligned countable roster at fixed lattice, even when old values change. This does not infer norm convergence from pointwise convergence. It assumes control of the original weighted tails and preservation of the support conventions.

## 4. Constructing the Sprint22 rows

Use the level-$s$ torus of mesh $m_s=n_0L^s$ per physical unit and $d m_s$ sites per axis. Suppose each $X_i$ has its actual connected cover by $n_i$ balls of radius $b_s$ in lattice units. The diameter bound in Regions 249–254 gives a periodic distance at most $(2b_s+1)n_i$ between any two of its sites. Thus $v=(2b_s+1)^4$ works, and hitting a site at shell $k$ restricts the anchors to at most $[2(2b_s+1)k+1]^4$ residues. This gives $C_h=(4b_s+3)^4$. For additional fixed enlargements include them in the recorded supports first.

Let both evaluated marks have compact profiles in $[-B,B]^4$ at torus maximum-distance gap $\delta>0$. Assume a nonzero marked input meets the corresponding profile on its actual descendants. For $b_i$ require both incidences. This holds for evaluations supported on those argument sets and vanishing upon restriction of either profile to zero. A diagonal jet involving both disjoint profiles vanishes. Keep any prescribed scalar extraction at identity and its masks separate from evaluation of the coefficient on a general configuration.

A connected graph joins the designated anchor to each marked support through actual intersections. On a simple path, sum the diameters above and add the final descendant displacement $O(1/m_s)$ from Tests 44–59. By Tests (1), for a fixed $D_0\ge1$, both arguments then lie within
$$
 D_0(1+w_T)\mu^{-s},\qquad \mu=L^{19/20},
$$
of the designated anchor in the torus maximum metric. The argument uses the triangle inequality on the torus, including large wrapping supports. Choose a coordinate realizing the maximum circle distance between the two arguments. It is separated by $\delta$ modulo every translate. Choose the two lifts of the anchor in that coordinate independently. On the remaining coordinates one incident argument suffices. For fixed Euclidean boxes with a maximum-norm gap, $d\ge2B+\delta$ ensures the same gap on the torus.

**With two units of decay on the post-Wick inputs**, take $\lambda=1/2$ and index the *summation* shells by $k=\lfloor w_T/4\rfloor$. Then $2k\le w_T/2$ and $1+w_T\le4(1+k)$. Choose the integer $C_*= \lceil4D_0\rceil$. In each bin $(o,k)$ set
$$
 \mathrm{entry}(o,k)=\sum_{T\text{ in bin}}\Phi_T(c_T),\qquad
 \mathrm{cost}(o,k)=\mathrm{fee}(o,k)
       =\sum_{T\text{ in bin}}\|\Phi_T(c_T)\|.
$$
Here $\Phi_T$ is a prescribed norm-nonincreasing linear reading into a complete normed space, for example a scalar coefficient projection in the sum norm. A uniform bound $A_*$ on these maps multiplies the budget by $A_*$. If their domains are different, use the bounds for precisely the inputs being read. Equation (1) proves the rooted inequality of Sprint22LocalizedCover for every finite prefix with budget $E_s=A_*(g_b+4800 C_h g_p g_q/u)$ and factor one. The two lifts prove both its support condition and Sprint22TwoMarkCluster's `Bridge` for every nonzero fee. Triangle inequality proves the entry estimate. No distance tilt from Sprint23AbsolutePairs has been counted a second time.

Thus, if these budgets are at most $K_*\varepsilon G^s$, the contribution of these regular mixed rows summed over any finite set of scales is bounded by
$$
 K_*\varepsilon\,\mathrm{clusterPrice}(B,C_*,n_0,L,\delta,\mu,G).
$$
The same binning without the second incidence gives the single-source terminal rows. For a Taylor loss proportional to $(1+w_T)^4$, use at most $4^4(1+k)^4$ and the corresponding factor in `Layer`. The physical short/long decision, choice of lift, masks, root and Taylor point always use the original data **before** binning. If a literal exponent-two estimate on the original cover is needed for another blocking step, take $\lambda=2$ in (1) with incoming exponent $7/2$, and use $n_{b_s}(\bigcup X_i)\le w_T$ by chaining the connected covers at intersections. The weaker two-unit input does not by this argument supply such a reentry norm.

For finite rosters and a finite-dimensional real normed coefficient algebra, a second argument works when the output record can be discarded. Apply Sprint23AbsolutePairs directly with distance to the right profile divided by twice a bound on diameter plus descendant reach per unit of cover. If this latter bound is $D_1\mu^{-s}$, take $r(x)=\operatorname{dist}(x,B_2)\mu^s/(2D_1)$ in physical units and separation parameter $\delta\mu^s/(2D_1)$. The Lipschitz property of distance verifies all three profile inequalities. The left roster sum $\sum_j\|p_j\|e^{n_j}$ is bounded by $300[2(B+\lceil D_1\rceil)+1]^4 m_s^4 g_p$ for exponent-two input, by counting only the nonzero evaluated left entries in each shell. This independently yields a summable period bound for the birth term alone, with no claim on the cover of the result.

The geometry does not introduce uncontrolled scale growth in these constants. For example, set $u=1/(4v)$ with the displayed $v$. Tests 88–90 then gives $C_h/u=O((1+s)^{16})$ at fixed starting data. Any additional fixed exponential in $s$ can absorb this polynomial in the marked budget, by boundedness of $(1+s)^{16}a^{-s}$ for $a>1$. The smallness of the unmarked input still has to hold at each scale.

## 5. A common bound for every deletion

The proof of §3 gives more than (2) for compact profiles. The retained logarithm, and separately the deleted part with its minus sign, each use a subseries of the same marked monomials. All entries in the absolute sum (1) are nonnegative. Hence the two parts **separately** satisfy (1) and the period estimates of §4 with the original constants, uniformly in $D$, with no factor $|D|$. This applies when $D$ is the union of an arbitrary fixed exceptional packing. The unmarked cost of either part is at most $|V|h_a$ by the site estimate in §2. A term of a prescribed numerical scalar can be extracted from the unrestricted logarithm once, keeping the signed deletion in the other factor. A packing-dependent scalar cannot be cancelled by the common integrated vacuum in this way. See DENOMINATOR §2 for the estimate after summing the packings.

## 6. How much spare decay is sufficient

For any $\sigma>0$ one may instead define $g_c^{(\sigma)}$ using exponent $\lambda+\sigma$ and require $2uv\le\sigma/2$, $0<u\le1$. Use the same $h_c$. The shell argument now gives
$$
 h_c\le C_h C_\sigma g_c^{(\sigma)},\qquad
 C_\sigma=\sum_{k\ge0}(1+k)^4e^{-\sigma k/2}
       \le 24(1-e^{-\sigma/2})^{-5}.
$$
Indeed $(1+k)^4\le24\binom{k+4}4$, and the generating function follows by multiplying five geometric series. Since $K^{|X_i|}\le H^{|X_i|}\le e^{\sigma n_i/2}$, §§2–3 apply unchanged under $h_a\le u/16$. The right side of (1) becomes $g_b^{(\sigma)}+16 C_h C_\sigma g_p^{(\sigma)}g_q^{(\sigma)}/u$. In particular, any fixed spare $\sigma>0$ beyond exponent two suffices for that output exponent at the indicated smaller unmarked budget. No uniformity as $\sigma\downarrow0$ is asserted.

### Why unchanged cover decay would require more input

Here is a test of the interface using true geometric covers. Fix a mesh and ball radius, and take larger and larger four-tori. Let $Y$ be a growing line of sites with no winding, containing two distinct fixed sites $x_1,x_2$. Set $n=n_{b_s}(Y)$. Put a singleton activity $-\gamma$ on each site of $Y$. Give a new index of support $Y$ and anchor $x_1$ only a $p$ entry $e^{-2n}$, and a new index of support $\{x_2\}$ only a $q$ entry $e^{-2}$. Both marks can be evaluated at the indicated sites, in disjoint fixed physical neighborhoods. All $b$'s vanish. With $\lambda=1/2$ the two marked rooted budgets are one and $g_a=e^2\gamma$. Choose $0<\gamma<1$ so $300 C_h e^2\gamma\le u/16$, with $v,C_h,u$ fixed as above. The exact unmarked gas is $(1-\gamma)^{|Y|}$. The marks compete, so the only term in (4) is
$$
        -e^{-2n-2}(1-\gamma)^{-|Y|-1}.
$$
Every contributing connected monomial has union $Y$. Even after collecting them, multiplying the absolute result by $e^{2n}$ leaves $e^{-2}(1-\gamma)^{-|Y|-1}$, which diverges with the period. Thus these rooted hypotheses alone cannot control the same exponent-two output on the original covers, even for a pure birth. The example tests the abstract intersection gas. It makes no claim that these coefficients come from the fitted overlap regulator.

## 7. What the connection supplies

The construction provides a scalar or normed row of a regular logarithm on a specified common roster. The prescribed extraction of a short masked scalar is $\chi f=c+\chi(f-c)-(1-\chi)c$, $c=f(1)$, as in Local 362–386. For the $c$ row one uses estimates at the identity with the old support data. Long masked terms are retained. A grouping on which the extraction or anchor choice changes has to be split before applying the argument, with corresponding summed budgets. Roots may be assigned to the first incident mark as in Connected 45–59. The input norms must cover the physical external tests and any such splitting.

The proof does not supply the first integrated-component estimates, the full derivative norms across changes of chart, the sums over admissible flagged families with assigned and negative tests, or the multiscale decay of the inputs. In particular the bound on $b$ is necessary for transport in (1). Sprint23CommonLog bounds a difference in which this term was removed. To see the distinction, take one nonempty support with $a=p=q=0$. Its gas is $1+\alpha\beta b$, its birth term is zero and its mixed logarithm is exactly $b$. This is a check of the interface, with no assertion that an arbitrary $b$ occurs on the physical trajectory.
