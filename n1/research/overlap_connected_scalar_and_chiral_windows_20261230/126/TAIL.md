# The scalar contribution to a connected ultraviolet tail

Use the fixed history, spin signs and normalizations in [the review](README.md). Source names are keys in [SOURCES.tsv](SOURCES.tsv). In particular, assume the analytic estimates in Insertions, Linear, Inverse, Tests, Connected and Collision with their original hypotheses. The improvement below concerns the **same** local subtraction and the **same** prescribed pair insertion. No comparison of two cutoffs is used.

## 1. What the exponent measures

For a finite ordered source list give label $j$ weight $r\omega_j$, where $\omega_j\ge0$ and $\sum_j\omega_j\le1$. Zero weights can be dropped. The rooted cost is Connected (1). It sums the weighted absolute costs with cover factor $e^{2n}$ at a root and then takes the worst root. At each entry and monomial take the test supremum **after** collecting original positions, before summing entries. Retain all six regular gauge derivative bounds and exceptional values. Disjoint labels multiply, repeated labels give zero and Koszul signs are taken once. The degree below is label degree.

Write $W_s$ for the scalar extracted at $s+1\to s$, $W_s^{\rm loc}$ for the scalar subtracted in Scalar (3), and
$$
 Y_{t,N}=\sum_{t\le s<N}(W_s-W_s^{\rm loc}).
$$
Degree one vanishes for odd sources and is subtracted in full for independent even sources. In physical evaluations use $r\omega_j/8$ and unit $C^4$ profiles in a fixed physical box $B$ with the assigned transitions. Each profile has support in that box. Norms of evaluated coefficients are weighted $\ell^1$. We prove
$$
 \sum_{t\le s<N}\|W_s-W_s^{\rm loc}\|_{\rm phys}
 \le C_B r^2\frac{(2/L)^t}{1-2/L}.                                      \tag{1}
$$
The range $t\ge N$ is empty. The old exponent $57/100$ follows independently in Sections 2 and 3. Section 4 first obtains a gain of at least $79/100$ with the original test norm and then proves (1) with a different **estimating** test length for degrees one and two. All bounds hold uniformly in the number of labels, depth and period under the indicated common constants. They allow uniformly bounded moving reference directions by labelwise multilinearity. The argument using coordinate copies in §5 applies to these directions throughout. Constants may depend on the box, the initial mesh and fixed scheme. A rate with gain exactly one is not claimed.

## 2. The two passes through degree two

Put $\epsilon=1/100$, $\alpha=1/2-2\epsilon=12/25$, $q=L^{-\epsilon}$. First estimate at weights $r\omega_j L^{\alpha s}$ with Tests' $\rho_s=L^{-9s/10}$. Let $T_s$ act on one child root. For each parity block $w=7/2$ (odd) or $3$ (even), the numerical columns satisfy
$$
 B_s^o=L^{-4}\sum_{u\to o}T_s U_{s+1}^u,\qquad
 M_s=P_w B_s^o,\qquad U_s^o=B_s^o M_s^{-1},\qquad
 D_s^o=L^{-4}\sum_{u\to o}(T_s D_{s+1}^u)M_s^{-1}.
$$
Here $D$ carries the profiles, $P_w^{\rm c}D=1$, and $D$ is uniformly bounded. Its two arguments in a diagonal insertion originate at the **same finest site**. The full linear map $\mathcal T_s$ sums all children without an average or inverse. Account for the scalar part separately. Use the coefficient-independent placements and common ball of Inverse 49–78. The averaged matrices are root independent in the lifted frames. Individual offsets need not have the same matrix. With
$$
 C_{s,0}=M_{s-1}^{-1}\cdots M_0^{-1},\qquad C_{0,0}=1,
$$
the linear insertion is $a_s^4D_s^o C_{s,0}v_0$. By Inverse 105–117, $\|M_s^{-1}\|\le2L^w\le L^{w+\epsilon}$ for large $L$. Hence its cost $J_s$ satisfies
$$
 J_s\le j q^s,\qquad j=C_J r,\qquad
 4-7/2-\epsilon-\alpha=\epsilon.
$$
This uses Insertions' raw flag estimate at $N$. It presupposes bounded reference data $v_0$. The [bare-direction calculation](CLOVER.md) determines when that presupposition holds.

Increase $p_s=C_{L,h}(1+b_{s+1}+S_{x_{s+1}})^C$ to absorb fixed projection and geometric-series constants. At fixed parameters, $\log p_s=o(s)$, so $P=\sup_s p_s q^s<\infty$. In the next formulas letters in recursions on arrays denote signed objects and letters in inequalities denote their nonnegative costs.

**Descending pass.** Start at $Q_N=Z_N=0$. At step $s$ form $A_s=\mathcal T_s Q_{s+1}+[\mathcal N_s(J_{s+1})]_2$. Extract $Z_s=P_3^{\rm c}(A_s)_{\rm even}$, and put $Q_s=A_s-D_s Z_s$. Mixed parity pairs have odd field parity and no projection. After changing both label weights, the even complement and odd transfer factors are at most
$$
 C L^{1-9/10-2\alpha}=C L^{-43/50},\qquad
 C L^{1/2-2\alpha}=C L^{-23/50}.
$$
  Their maximum is at most $1/2$ for large $L$. Connected (3) gives the homogeneous birth term without involving the full input. Thus
$$
 Q_s+Z_s\le Q_{s+1}/2+p_s J_{s+1}^2\le 2Pj^2q^s
$$
  by descending induction, since $p_s J_{s+1}^2\le Pj^2 q^s$.

**Ascending pass.** Start at $v_0^{\rm pair}=0$. On each child use the even matrix in the **signed** rule
$$
 v_{s+1}^u=L^{-4}M_s^{-1}(v_s^o-Z_s^o).
$$
  The cost factor after increasing the two label weights is at most $L^{-4+3+\epsilon+2\alpha}=q^3\le q/2$. By ascending induction the cost $V_s$ of $v_s^{\rm pair}$ satisfies $V_s\le 2Pj^2 q^s$. Indeed $V_{s+1}\le(q/2)(V_s+Z_s)$. The identity for $D_s$ gives exactly $D_s(v_s-Z_s)$ on return. The full pair is $H_s=Q_s+D_s v_s$ and its cost is at most $(1+D)2Pj^2 q^s$, where $D$ bounds the column norms.

The second pass therefore retains the future scalar generated by transporting each inserted diagonal. Dropping $Z_s$ on descent without lifting its negative on ascent would give a different functional.

## 3. Higher degrees, localization and the old exponent

Write $R_s$ for degree at least three in the nonscalar input, with $R_N=0$, and $G_s=J_s+H_s+R_s$ for the sum of costs. Choose $r$ so $2Pj\le1/2$ and $(2(1+D)+8)Pj^2\le j$. If $G_{s+1}\le2j q^{s+1}$ then $p_s G_{s+1}\le1/2$. The full nonlinear estimate is now applicable. The linear factor $C L^{1-3\alpha}=C L^{-11/25}$ is at most $1/2$. Induction gives
$$
 R_s\le R_{s+1}/2+p_s G_{s+1}^2\le8Pj^2 q^s,\quad G_s\le2j q^s.
$$
At degree at least two the extracted scalar costs at most
$$
 C L^{1-2\alpha}(H_{s+1}+R_{s+1})+p_s G_{s+1}^2\le C' r^2 q^s.       \tag{2}
$$
The scalar multiplier $C L^{1-2\alpha}$ can exceed one. It occurs only once per extraction.

At a short entry expand about its specified microscopic center, through **total** order $m-1$, with $1\le m\le4$. Stop each branch at its first remainder. At degree $b$ the positive orders sum to $m$, with at most $\binom{b+m-1}m$ stopped branches. If $D_X$ bounds the lifted diameter, an order $i\ge1$ costs
$$
 C_i(D_X^i+\rho_s D_X^{i-1})\le C_i'(1+n)^i\rho_s^i                  \tag{3}
$$
by value and derivative Taylor estimates and $D_X\le C(1+n)b_s a_s$. This includes a remainder of order $i$, using derivatives only through $i$. The separated signed translates cost a fixed factor. For a long entry the diameter threshold $d/8$ and $d\ge1$ give $1\le C(1+n)^m\rho_s^m$, and the subtraction is zero. The physical radius pays four per argument as in Scalar 126–136 and leaves $2^{-b}L^{-\alpha bs}$. Thus the degree factor $(1+b)^m2^{-b}$ is uniformly bounded. The case $m=0$ uses the original value.

For each cover number $n$, count roots **before** summing out the cover weight. A nonzero value or a nonzero local evaluation requires the enlarged lift to meet $B$. Counting lifted coordinates first gives at most $C_B n_0^4 L^{4s}(1+n)^4$ possible roots, also for a wrapping support. Multiply by (2) at a root and remove $e^{2n}$. The cover sum is bounded using $\sum_{n\ge0}(1+n)^8e^{-2n}<\infty$. Nothing here counts the whole period. For degrees $b\ge k\ge2$ the resulting gain is
$$
 g(k,m)=\epsilon+\alpha k+9m/10-4,\qquad
 g(2,4)=57/100,\qquad g(3,4)=21/20.                                \tag{4}
$$
Summing $L^{-s g(k,m)}$ on $[t,N)$ gives the claimed geometric estimate whenever the gain is positive. The optional shorter orders in 103 have positive gains as well. Their finite local differences need not vanish. For (1) keep $m=4$ and retain (4) unchanged for all $b\ge3$.

## 4. A separate quadratic estimate

The restrictive power in (4) comes from using one estimate for all degrees. Degree two has only the quadratic birth from two linear insertions and linear propagation. This triangular structure permits a second estimate on the very same entries.

### 4.1 Two admissible test lengths

Use weights $r\omega_j$ at both ends in degrees one and two. First use the original test length $\rho_s$. For the second estimate set
$$
 \sigma_s=(1+s)^2 L^{-s}.
$$
Here are the changes required to justify using $\sigma$ in Tests and Connected. They matter because a bound in the $\rho$ test norm does not directly control the larger set of $\sigma$ tests.

1. Use the local tests of Tests 44–78 with supremum at most one and Lipschitz constant at most $1/\sigma_s$. We have $\sigma_0=1$, $\sigma_{s+1}/\sigma_s\le4/L$, $b_s a_s\le C\sigma_s$ and $a_s/\sigma_s\le1/n_0\le1/L$ by Tests 80–91 and 217–218. In particular $b_{s+1}a_{s+1}/\sigma_s\le4C/L$. Parent tests restrict to admissible child tests. Constants in these comparisons can be fixed before taking $L$ large with the stipulated delays.
2. On a short child support subtract a profile's value at the lifted input root. Its supremum on that support is at most $C(1+n)/L$ and its Lipschitz seminorm times $\sigma_{s+1}$ is at most $4/L$. Across signed copies use their separation and the same supremum. For two arguments telescope the difference of the products. The spare input cover exponent absorbs $1+n$. For constant arguments the same numerical aggregate on the common ball has zero reading on the complement. Apply the second line of Linear (1) to this aggregate and the first to every difference. Long, exceptional and flag restoration estimates in Tests 137–169 used absolute bounds without this cancellation. Thus for the complement the one-root gain is $C L^{-w-1}$ with the new tests. General input still has $C L^{-w}$ by restriction and Linear's common majorants.
3. In the diagonal column induction expand at the parent site. The child's cell now costs $C(a_s/\sigma_s+\sigma_{s+1}/\sigma_s)\le C'/L$ per difference. After the inverse bound below, the multiplier of the previous column bound is at most $4C''/(3L)$. The constant term is the same numerical $U_s^o$, and the initial raw cost uses just values. This proves the uniform column bound, including for the even diagonal, by the induction in Tests 195–238.
4. The required nonlinear assertion is just the $k=2$ term of Connected (3). In its proof a fixed parent tuple restricts to the child argument sets inside the enlarged output support. Each of the two distinct-label evaluations is bounded by its own child norm after its original position sums. The disjoint-label product bound and the zero rule for repeated labels are unchanged. Hit sums, the cover reserve, the matching of slots, flags and the integration kernels in Connected 151–274 are independent of the test Lipschitz constant. The same hit polynomial $p_s$ therefore works up to a fixed multiplier. There is no derivative of a profile in a gauge estimate. This argument uses only homogeneous degree two and does not transfer an arbitrary nonlinear bound by norm equivalence.

The numerical matrices, scalar extraction, profile values and local Taylor terms are identical in both estimates. In particular, the higher-degree proof in §3 still runs in the original norm.

### 4.2 The quadratic recurrence in either norm

The delay gives $t_s/t_{s+1}\ge1$ (see [the review](README.md)). The error $1/4$ in Inverse 105–113 now gives $\|M_s^{-1}\|\le (4/3)L^w$ on **both** blocks by the reverse triangle inequality. Put $\lambda=17/(9L)$. Write tildes for costs at the constant label weights. Then
$$
 \widetilde J_s\le C r((4/3)L^{-1/2})^s,\qquad
 p_s\widetilde J_{s+1}^2\le C' r^2\lambda^s,
$$
because $\sup_s p_s(16/17)^s<\infty$. In the downward recursion the even complement costs at most $C L^{1/10}$ for $\rho$, or $C$ for $\sigma$. The mixed odd pair costs at most $C L^{1/2}$. These constants include the projection and the bounded diagonal column. Hence
$$
 \widetilde Q_s+\widetilde Z_s\le C L^{1/2}\widetilde Q_{s+1}+C' r^2\lambda^s
 \le 2C' r^2\lambda^s
$$
for $C L^{1/2}\lambda\le1/2$. In the upward recursion the factor per child is $4/(3L)$, whose ratio to $\lambda$ is $12/17<1$. Dividing by $r^2\lambda^{s+1}$ and summing the resulting geometric series bounds $\widetilde V_s$ and thus $\widetilde H_s$ by $C''r^2\lambda^s$. The quadratic scalar alone satisfies
$$
 \widetilde W_{s,2}\le C L\widetilde H_{s+1}+p_s\widetilde J_{s+1}^2
 \le C'''r^2\lambda^s.                                                \tag{5}
$$
The multiplier $L\lambda$ is bounded. Each estimate was made on the array recurrence before taking norms.

### 4.3 Two spatial sums

With $\rho$ retain $D_X\le C(1+n)\sigma_s$ inside (3). Since $\sigma_s\le C_L\rho_s$, each positive order $i$ costs at most $C_L(1+n)^i \sigma_s^{i-1}\rho_s$. With two arguments, at most two costs are positive. Their total order four therefore costs at most $C_L(1+n)^4\sigma_s^2\rho_s^2$. For a long entry use $1\le C(1+n)^4\sigma_s^4$. Applying the root count in §3 to (5) yields
$$
 C_B r^2 (1+s)^4 \big((17/9)L^{-4/5}\big)^s
 \le C'_B r^2 (2L^{-4/5})^s.
$$
Here $(1+s)^4(17/18)^s$ is bounded. This already gives gain at least $79/100$ if $2\le L^{1/100}$, with the old tests throughout.

With $\sigma$, (3) costs at most $C(1+n)^4\sigma_s^4$ for the whole remainder, also on long entries. Now the same sum is bounded by
$$
 C_B r^2(1+s)^8 (17/(9L))^s \le C'_B r^2(2/L)^s .
$$
The higher-degree rate $L^{-21/20}$ from (4) is smaller. Sum over $s$ to obtain (1), which in particular gives gain at least $99/100$ for the same large $L$. These are analytic deductions from the named estimates. They are outside the checked arithmetic of 103.

### 4.4 Dependence on the choice of ratio

One can replace the factor $2/L$ in (1) by $(1+6c/L)/L$ with $c$ fixed before $L$. Indeed Inverse 105–111 gives an error at most $c/L$ in $L^w M_s-H_\tau$, with a common $c\ge1$ for both blocks. Put $z=c/L\le1/6$. Then $\mu=(1-z)^{-1}$ replaces $4/3$ and $\mu^2\le1+4z$, since $(1+4z)(1-z)^2-1=z(2-7z+4z^2)\ge0$. In §4.2 use $\lambda=(1+5z)/L$. Both $\mu^2/(L\lambda)$ and $\mu/(L\lambda)$ are strictly below one. They absorb the subexponential birth loss and sum the forward recurrence, respectively. The backward multiplier remains at most $2C/\sqrt L$. In §4.3 the ratio $(1+5z)/(1+6z)<1$ absorbs the polynomial. The prefactor is allowed to depend on $L$ throughout. This refinement does not give an endpoint estimate at $1/L$.

## 5. The common vacuum and a separate bound on the whole logarithm

Integrate first, retaining the same unmarked history. Denote by $F=M/Z$ the normalized numerator with precisely the selected scalar factors omitted, $Z=M_\varnothing\ne0$. In the finite commutative total-even source algebra the positive-degree ideal is nilpotent. Over $\mathbb C$, the exponential on this ideal $\mathfrak m$ and the logarithm on $1+\mathfrak m$ are mutually inverse. This follows by reducing the univariate formal identities modulo the nilpotency index, and the binomial formula gives multiplicativity of the exponential on commuting sums. Thus
$$
 \log(e^{Y_{t,N}}F)-\log F=Y_{t,N}.                                  \tag{6}
$$
The scalar factors are field independent and have no body change. Work first in the exponent order of Connected. The reporting sign in Birth 62–72 on $b$ odd labels is $(-1)^{b(b-1)/2}$, applied once to the whole coefficient including the subtractions. On disjoint monomials with $b,b'$ odd-label counts the defect of multiplicativity is $(-1)^{bb'}=1$ since the surviving scalar monomials each have an even number of odd labels. Thus the same comparison holds in the reported order. A monomial squares to zero and overlaps among monomials are allowed. Collect absolutely by **scale and monomial** before using a finite product. Equivalently, the Euler identity in 103 gives (6) after dividing each positive-degree coefficient by its degree. No norm bound on $F^{-1}$ and no pointwise inversion of a Pfaffian enter (6). Equation (1) bounds exactly this log difference. Changing a cutoff, a source-dependent fit, the denominator or the remaining numerator would invalidate this inference.

There is an additional result in the selected all-antiperiodic setting. Scalar (7) by itself has an extensive factor. **APRadius (1)** provides a different input for the microscopic physical functional with the matching birth prescription of Birth Sections 1 and 3, no auxiliary tests and a fixed box. After the period-dependent delays it gives $\|F_N\|_\eta\le C_B$ and $(F_N)_\varnothing=1$. At $\eta'=\eta/(2\max(1,C_B))$,
$$
 \|F_N-1\|_{\eta'}\le1/2,\qquad
 \|\log F_N\|_{\eta'}\le\sum_{j\ge1}2^{-j}/j=\log 2.
$$
The first inequality uses one radius factor on each nonempty subset, the second uses submultiplicativity of the weighted coefficient sum. This is a bound on the **whole** logarithm at a smaller radius under the extra theorem. Combining with (6) bounds its scalar-truncated version on the common smaller radius. For uniformly bounded moving directions first split each label into coordinate copies with weights $\omega_j|v_{jc}|/K$, $K\ge1$ bounding the coordinate $\ell^1$ norms. Multiply by phases and identify copies of the same label in the original order, killing repeats. Multilinearity gives the same bound at radius $\eta'/K$. This argument concerns unobserved physical source coefficients. It gives neither total variation control of a log of a measure nor a result for arbitrary additional observations.

## 6. What descends to the measured levels

Assume additionally APContinuation (1)–(2), including fixed physical resolution and observation classes, shared measured paths and births, joint subtractions and the period and class delays there. In the measured rule a new left source is pulled back by the signed mean $(Q')^T/\sqrt3$ and the generating polynomial is multiplied by $\exp((\eta')^T C_{k+1}^{-1}\eta'/6)$. The rule maps the old observations and all their cross terms jointly. APRaw (1) uses the same history when restoring the prescribed equation contacts. For two measured widths $h,h'$ the common noise weight in APMeasured (1) is
$$
 \sum_{l=1}^{\min(k,k')}a\,3^{l-1}=a(\min(h,h')-1)/2,\qquad h=3^k,\quad h'=3^{k'}.
$$
There is no special obstruction at the third step in this prescribed class. There is also no identification of the measured kernel with the auxiliary integration.

For the physical current and pair labels let $Y=Y_{t,N}$ be the same numerical polynomial as in (6). At the original birth multiplying by $e^{-Y}$ removes the selected scalar remainder from the unobserved reading. Use the same multiplication on **every** extended measured list. It is independent of all gauge, noise and spectator arguments and commutes with the measured pullback and pushforward, since it is even and contains none of the fresh variables. Sublist consistency follows because all coefficients of $Y$ use only their own physical labels. This defines the comparison on extended lists without assuming a scalar decomposition for a different conditional law.

Write $\mathcal P_k$ for the normalized readings of APContinuation at stop $k$. At common allowed radii, shrinking the current and pair radius to fit (1), put $D_t=C_Br^2(2/L)^t/(1-2/L)$. For each fixed complete test list with the assigned budgets, the weighted coefficient variation of a numerical factor times a measure is at most the product of the factor's absolute coefficient sum and the measure's weighted variation. Indeed expand on disjoint sublists and use multiplicativity of the weights and the triangle inequality for measures. Therefore
$$
 \sup_{0\le k\le J}\|(e^{-Y}-1)\mathcal P_k\|_{\rm cont}
 \le (e^{D_t}-1)\sup_{0\le k\le J}\|\mathcal P_k\|_{\rm cont}
 \le C_{\mathcal B,s,R,R_g}(e^{D_t}-1).                              \tag{7}
$$
The supremum is taken after testing the complete union of lists. No factor is iterated per measured step. This is a bound for a specified scalar perturbation in the physical continuation norm. In particular it does not require a logarithm of a measure. With all observations integrated out and the empty coefficient one, the same smaller-radius argument as in §5 bounds the connected log of the resulting normalized polynomials. APContinuation 79–89 and 229–243 exclude the inference to unrestricted microscopic gauge variation or a separate index projection through the renormalized columns.
