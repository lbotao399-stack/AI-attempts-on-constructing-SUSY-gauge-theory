# Physical coincidences with the raw auxiliary output

We give a product on **all** smooth joint tests for the original two equations and six breaking parts of the selected adjoint $SU(2)$ theory in current units, with the raw as well as centered output spinors. It is a prescription on the marked integration. In particular the new counterterms can be placed on **intermediate** levels. The statement does not assert that one can realize all of them by changing the microscopic action.

Use [Raw slots](raw_singletons.md) with all its hypotheses, in particular the common strengthened choices, [Physical products](../overlap_schedule_products_dec26.md), [Expansion](../overlap_breaking_multiple_rows_dec28.md) and [Several breakings](../overlap_breaking_multiple_products_dec28.md). Include [Limits section 2](../overlap_schedule_limits_dec26.md) with its selections and order of limits. Take the unmeasured history and exterior output at any fixed level $t$ and selected period $d$. This theorem allows arbitrary **physical** coincidences, without the extra elementary observations of [the separated graph theorem](passive_measured.md). Write $Y$ for the centered product of Several breakings with the sum of the two output species. Keep all its subtractions.

**Result.** There is one prescription $Y_{\rm r}$ with the following properties.

* On separated smooth supports, for sufficiently fine starts it gives exactly the original raw joint insertion. For general tests every extra term relative to the raw action on the uncorrected physical word is incident on a physical diagonal, in the sense in section 2. There are no incident choices at a single physical label.
* At every fixed extraction $I$, with $y=x_N$ and $\epsilon>0$,
$$
     \boxed{\displaystyle
     \|[Y_{\rm r}-Y]_I\|_{\rm TV}
             \le C_{\epsilon,I,t,d}\,y^{-1/6+\epsilon}.}             \tag{1}
$$
  Here the constant includes a finite smooth seminorm of the joint test. This holds before any final bra. The prescription is independent of $t$ in the range specified below. At fixed $t,d$ the comparison includes the entire exterior polynomial.
* In particular the limiting substitutions are those of [Several breakings (1)](../overlap_breaking_multiple_products_dec28.md), including its coinciding products, numerical terms, spin projections and independent test derivatives. E.g. two parts $i,j$ give $\ell^i\ell^j T(J^\flat(\partial f),J^\flat(\partial g))$ on the same output with summed sources. This follows first at fixed selected period, with the corresponding fixed-period coefficients, then on the local reads in the selected period limit. The estimate in (1) need not be uniform in $d$.

## 1. The initial terms

Use independent square-zero labels in field order, keeping the sign and final coefficient convention of [Startup section 4](../overlap_breaking_multiple_start_dec28.md). Count one physical position for each original row, including one hit on any number of its letters. In addition label the copies of the single-site sum of [Raw slots (2)](raw_singletons.md). These have no physical position. Use their exponential divisor and both copies of the external variables before identification. Let $p$ denote the external degree, $k$ the number of physical positions of a connected array. Its ordinary parity is $k-p\bmod 2$.

At $p=0$ use the entire original construction. This includes the two sums by parts, the bracket placements, the field stencils of Several breakings (3) and **all** its numerical terms. Use (3) of Expansion on unshifted rows in sublists, retaining the differences in their prescribed form. On an actual singleton keep all the terms of the raw shift [Raw slots (1)](raw_singletons.md) at $p>0$. In particular these are applied to the original row before any fitting. On a bare multi-label field counterterm keep just its centered prescription. Equivalently, if one starts with the raw shift on such a counterterm, subtract its positive external degree there. It is still a stencil at one physical position. This specifies all starting terms. The full sum on each unshifted singleton is exactly the original one by Expansion section 3, also with a passive spectator. Keeping its placements is important in constructing subsequent contacts.

Denote the connected nonscalar array at level $l$ by $G_l$, using the sum of the child placements and the original guard corrections for every linear transfer $\mathcal T_l$. On a positive-degree singleton from a physical label or an extra copy use the placement and bound of [Raw slots (3) and section 3](raw_singletons.md). In a joining that placement is one of the actual receiving sites. Use the common assignment of [Columns section 1](../overlap_schedule_columns_dec26.md) for the output, averaging the allowed marked anchors before further use. Where there are no physical positions one can average over the incident copies. At a fixed assignment use the central child for the argument of a local term.

## 2. One rule for a collision

Define
$$
 c(N)=\max\{0\le l\le N:\ m_l\le\exp\sqrt{\log(2+y)}\}.
$$
This level tends to infinity and $m_{c(N)}=y^{o(1)}$. Use the same level for every word, every $d$ and every output $t\le c(N)$. Let $F_l$ be the **nonlinear** connected forcing at the indicated labels and external degree from level $l+1$ to $l$. It sums over partitions into at least two nonempty proper parts. Include every distribution of the external degree. Use the actual signed maps of [External slots (2)–(3)](../overlap_microscopic_marks_transport_dec26.md). No unmarked term or linear transport occurs in $F_l$. For $p>0$ put
$$
 \begin{split}
 \sigma(k,p)&=
 \begin{cases}
       -1,&p\ge2,\\
       -1/2,&p=1,\ k\ {\rm odd},\\
       0,&p=1,\ k\ {\rm even},
 \end{cases}\\
 b(k,p)&=
 \begin{cases}
       \lfloor k/2+\sigma(k,p)\rfloor,& k\ge2,\\
       -1,&k=0,1 .
 \end{cases}                                                       \tag{2}
 \end{split}
$$
At $l\ge c(N)$ use the recursion
$$
 G_l(\Phi)=\mathcal T_l G_{l+1}(\Phi)
           +F_l(\Phi)-F_l^{\rm loc}(\Phi),\qquad
 F_l^{\rm loc}(\Phi)=F_l(\mathsf T_{b(k,p),z}\Phi)                  \tag{3}
$$
with the last term taken separately on each assigned short lifted support, central site $z$, as in [Physical products (8)](../overlap_schedule_products_dec26.md). Here $\Phi$ is the joint profile on the $k$ original positions. Use total Taylor degree in their displacements from $(z,\ldots,z)$, in the prescribed spin frames. Take zero local term for $b=-1$ or a failed short lift. One may further require $C(1+n)\rho_l<d/8$ for the cover size $n$ and a fixed geometric $C$ containing all the reads. Use a convention for which every omitted lift has $(1+n)\rho_l$ bounded below. Keep a single placement and chart on a grouped coefficient, including all of its profile evaluations. Below $c(N)$ use zero for $F_l^{\rm loc}$ always.

Thus (3) subtracts from the **new joining**, including all its already completed proper parts. Applying the Taylor polynomial to the entire transported array at each step would give a different recursion. The rule is finite for fixed cutoff and labels. It is local in the physical arguments since it uses jets on their diagonal, with a coefficient on the connected cover. Transport and further joins cannot move those profile arguments apart again. Smooth external tests prescribed in spin charts have the prescribed sign under a sheet change, with the original tensor transitions on open slots. Color covariance, parity and the external degree are preserved by the subtraction. Averaging placements uses the original symmetries of that step. This argument gives no additional translation covariance of the finite blocking lattice.

More explicitly, relative to the literal product on an uncompleted word, any altered term has at least one earliest changed vertex. For a bare contact this is an original multi-position counterterm, for a later change it is (3) or the original numerical Taylor term. It is supported where the corresponding arguments agree. In using [Expansion section 3](../overlap_breaking_multiple_rows_dec28.md) an original discrete derivative may displace a profile by a bounded number of fine sites. Allow this same shrinking neighborhood of the diagonal for that operation. No lower bound on the distance between the other arguments is imposed. For pairwise separated supports all these terms vanish at sufficiently fine start. Restoring the summed singletons gives the exact original raw expansion there. One can use (3) on linear combinations slot by slot, for instance defining $r_NJ_N^\sharp$ by the second line of Expansion (4). This preserves that equality without choosing a second completion for the right hand side.

## 3. The bound above the cut

Use the rooted norm of Raw slots including its moment and cover, and allow $D=10+2K$ derivatives per argument for a list of $K$ rows. Use tensor tests with the scaled norms $|f|_{D,s}$ there. The bounds hold with these profile suprema inside the sums on the assigned arrays. For clarity, in Raw slots section 2 the constant-profile term is a bounded matrix times evaluation at the receiving passive site. In a telescoping error it is the same matrix at the sending site times a difference of two evaluations. Their norms as maps on a unit profile ball obey the value and displacement bounds used there, also separately for each assignment. After making a difference use only the **absolute** one-occurrence estimate, with the color cancellations at each input array. These cancellations hold as identities on the test, including each of its derivatives. The pre-alignment remainder uses the same argument with the first moment of the bare support. The refined rotation estimate is only ever applied to the common constant-profile matrix. In positive-degree linear estimates below the same color cancellations hold before taking the test suprema. No assertion of a profile-wise supremum commuted through a signed sum over different profiles is needed.

On $p=0$ the per-root bound at $s$ for a physical sublist is, for any $\eta>0$,
$$
         C_{\eta,d} m_s^{k/2+\eta}\prod_i|f_i|_{D,s}.                \tag{4}
$$
In fact in [Several breakings (4)](../overlap_breaking_multiple_products_dec28.md) and Physical products (6) use dimension $9/2$ per row as an upper bound. For a dimension $7/2$ current in Expansion first apply those estimates on its independent profile. Moving the discrete derivative onto the given profile costs at most $C\rho_s^{-1}$ times the norm with one more derivative by the integral first difference, including its seam sign. This restores the power in (4). Enlarge the profile neighborhood by the possible fine offset. The outside coefficients of Expansion (5) are bounded. Use its differences as units in doing this. Do not split them into separately bounded terms. At the first joining retain [Startup (5)](../overlap_breaking_multiple_start_dec28.md) including its common failures. The raw replacements do not add a physical label or a new failure. The factors of the inhomogeneous norm for an exterior slot are exactly those in Raw slots.

For $p>0$ and $s\ge c(N)$ we claim the improved bound
$$
    \|G_s\|\le C_{\epsilon,\eta,I,d}
                 y^{-1/6+\epsilon}m_s^{k/2+\eta}
                                     \prod_i|f_i|_{D,s} .           \tag{5}
$$
Use $0<\epsilon<1/6$. For a singleton this is [Raw slots (3)](raw_singletons.md) and the estimate on (2) there. For any other list the initial positive-degree increment is zero. Induct on the total number of labels including copies of the quadratic sum, proving the claim for arbitrary small $\eta$ at each stage.

Fix $s$ and take the profiles of norm at most one at $s$. Estimate a forcing at $l\ge s$. First with unit profiles at $l+1$, the per-root cost of $F_l$ with spare cover exponent four is
$$
           C_{\epsilon,\xi,I,d}\,
                  y^{-1/6+\epsilon} m_l^{k/2+\xi}                  \tag{6}
$$
for every $\xi>0$. Indeed at least one part has positive degree, and one can discard additional gains. Use the induction with loss less than $\xi/(4q)$ on each of the $q$ parts, (4) on the ordinary parts, and [External slots (3)](../overlap_microscopic_marks_transport_dec26.md) with the hit convention of Raw slots section 4. The local polynomials and the fixed powers of $L_{l+1}$ fit in the remaining loss by [Physical products section 3](../overlap_schedule_products_dec26.md#3-uniform-bounds-and-the-second-start). This is an estimate at a forcing. There is no product of such losses over all levels.

Put $a=b(k,p)+1$. We show that for the prescribed tests at $s$ the difference $F_l-F_l^{\rm loc}$ gains
$$
       C_{I,d}(\rho_l/\rho_s)^a                                      \tag{7}
$$
in (6) on going to exponent two. On a short support of cover $n$ all original arguments needed in the evaluation, including the descendant positions of earlier local terms, lie within $C(1+n)\rho_l$ of $z$. This follows by the enlargement of Raw slots section 4 and the product support convention. Retain the central positions whenever a local evaluation is made. They are at assigned roots inside the enlarged support. On transforming a centered bare stencil by the upward recursion the coefficients are **numbers** in the translated jet bases by Physical products section 2. Its profile evaluations are at its fine root, with no dependency on profiles at coarser ancestors.

On this ball expand each factor through degree $b$ if $b\ge0$. With the weight $\rho_{l+1}$ per derivative, the degree $h$ term costs at most $C_I((1+n)\rho_l/\rho_s)^h$ on the unit ball of tests at $s$. The individual remainder costs the same with exponent $b+1$. For derivatives above $b$ this follows directly from their weights. Here one uses [Columns (1)](../overlap_schedule_columns_dec26.md), in particular
$$
    \rho_{l+1}\le C\rho_l,\qquad
    \rho_l/\rho_s\le C_\delta (m_s/m_l)^{1-\delta}
                        \quad(\delta>0),                            \tag{8}
$$
the latter by $b_l=\lceil(\log x_l)^2\rceil$ in the test length. For example $x_l=x_s+C\log(m_l/m_s)$ and a fixed power of $1+\log(m_l/m_s)$ costs an arbitrarily small power of that ratio. In applying the bounds on proper parts one can extend the polynomials and remainders on the ball by a smooth cutoff on the enlarged local chart, with derivative cost per order $C_I/((1+n)\rho_l)$. The scaled norms still obey the estimates just stated. Choose the same extension for every reading involved in the fixed assigned evaluation. This does not split any signed input by the positions of its descendants.

Terms remaining after subtraction have at least one remainder or combined order at least $a$. Equation (8) allows every surplus power to be paid by a constant and a polynomial in $1+n$. When no short lift is used the direct estimate suffices, since $(1+n)\rho_l\ge c_d$ and $\rho_s$ is bounded above. The spare cover pays for every indicated polynomial and the sum over cover sizes. This proves (7), also for $a=0$ by the direct bound. In particular the use of a Taylor polynomial on the forcing does not demand $b$ extra derivatives at each generation.

## 4. Summation and return to the output

From $l$ to $s$ use the product of the positive-degree **linear** bounds of External slots (2) with child counts. On the already evaluated difference of forcings this costs
$$
                 C_\xi(m_l/m_s)^{\sigma(k,p)+\xi}.                  \tag{9}
$$
The ordinary parity at $p=1$ explains the two different powers. Include all needed pre-ratio constants at index $j$ in the bound by $L(j)^{1/j}$ for late indices, as in Raw slots. At the finitely many earlier levels use fixed constants. Formula (9) uses neither another Taylor subtraction nor a small scale polynomial on each step. The parity and color hypotheses apply separately to the retained local term, with all its ordinary slots. There is no scalar on a positive-degree block.

Whenever $F_l$ can occur,
$$
                    a-k/2-\sigma(k,p)\ \ge\ 1/2.                    \tag{10}
$$
For $k\ge2$ this follows since the quantities in (2) are half-integral. For $k<2$ a joining must contain a copy of the quadratic sum, hence $p\ge2$. Thus (10) holds also with $a=0$. For two physical labels the subtraction goes through degree one at $p=1$, and through degree zero at every larger $p$. Merely removing a constant in both cases would leave a borderline sum at $p=1$.

Expand (3) by the last nonlinear step, transporting its already evaluated forcing to $s$. With (6)–(9) the resulting sum is at most
$$
 C y^{-1/6+\epsilon}m_s^{k/2+\xi}
     \sum_{l=s}^{N-1}
      (m_l/m_s)^{k/2+\sigma(k,p)-a+2\xi+a\delta}.
$$
Choose $\xi<\eta$ and $2\xi+a\delta<1/4$. The sum is bounded by $(1-3^{-1/4})^{-1}$. This proves (5).

At $c=c(N)$ use (5). Continue to $t$ by the original integration with no new subtractions. Uniformly at $t\le s\le c$ the bound on a positive-degree array for fixed smooth profiles is now at most
$$
                   C y^{-1/6+\epsilon}m_c^{C_I}.                     \tag{11}
$$
Indeed by induction each joining has at least one proper part with the gain, and a fixed power of $m_c$ pays for the other parts, the step costs, (4), (9) and the number of possible levels $1+\log_3 m_c$. This induction increases the power only a fixed number of times. The scaled tests cost a fixed constant here. There is no effect of any positive-degree array on the construction at $p=0$.

Restore the coefficient of the exponential with all the original numerical compensations, in the order of [Several breakings section 4](../overlap_breaking_multiple_products_dec28.md). At degree zero this is exactly $Y$. In the difference each partition has at least one positive-degree part. For the other parts use (11) and the fixed-level centered bounds, with the compensated scalars of Physical products (9) and Several breakings (5) and the finitely many pending local terms below $t$. One must sum those scalar differences **before** taking absolute values. The unmarked packing and vacuum lower bound are the original ones. At fixed $t,d$ all remaining root and external indices have fixed finite range, so the bounds apply after the exterior identification, the lower substitutions and the mass-one history kernels. The exponent has only a finite number of relevant coefficients since no primed variable can contract and the two output copies have fixed finite dimension. Thus (11), with $m_c^{C_I}\le C_\epsilon y^\epsilon$ and smaller initial loss, gives (1).

For smooth joint tests one may first work in a finite collection of spin charts with smaller interior supports and a partition of unity. Extend each localized function to a periodic box, expand in product Fourier modes and restore the individual smooth cutoffs. The product of the required $D$-derivative norms grows at most polynomially in the frequencies. The coefficients are absolutely summable against that polynomial with a fixed finite additional number of derivatives. This proves the asserted distribution bound and retains the same joint Taylor rule.

[Finite checks](check_raw_collisions.py) verify the powers, signs, Taylor rule and a recursion with several collision levels. They do not check the November integration hypotheses. Different local extensions at positive degree can give different answers. The proof does not identify an uncompleted coincident microscopic product with this extension, give a quantum master equation for the regulator, or prove estimates uniform in the output resolution.
