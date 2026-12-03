# Compact joint tests of spatially dressed gluino rows

The normalized signed Wilson–Majorana hierarchy has an explicit volume-uniform smooth-test seminorm on the following source chart. It holds for interacting compact links before either limit. It controls arbitrary joint tests of the row positions, at every fixed degree, including tests supported across coincidence sets. A separate calculation below explains the loss for a local scalar composite even after lower-degree contact subtractions.

## The physical source and its norm

Keep the original one-adjoint-Majorana Wilson integral, periodic spatial directions, antiperiodic temporal fermions, integrated temporal gauge holonomy, and the unsquared signed partition function. Take a physical rectangle $I\times Q$ in a lifted chart, $I$ of length $T$, $Q$ a half-open spatial cube of side $D$. All tests have support compactly inside its $r$-fold product. Choose periods large enough that the chart and the spatial dressings embed, and put the temporal cut outside the chart. If changing the chart representative crosses the cut, lift every odd row with its prescribed antiperiodic sign. The change is a scalar of modulus one in each affected slot. This uses no change to the trace boundary condition. Fix $0<a\le a_0$, the common positive lattice spacing, and $m\ge m_->-1$ in the admitted Wilson transfer range, for example $|m|\le1/2592$ with $m_-=-1/2592$.

At slot $j$ let $H_j(t,x;U_t)$ be a full spin-color coefficient row of Euclidean norm at most $h_j$, uniformly in $a$, the periods and the spatial links of its own time slice. Each contraction $H_j\lambda$ must be gauge invariant. A concrete choice is any unit spinor polarization times the adjoint row of the four-leaf spatial clover made of loops of physical side $R_a\ge R/2>0$, normalized by $R_a^{-2}$. The compact holonomy bound gives $h_j\le 2/R_a^2\le 8/R^2$ for this convention. A wave-function or coupling factor multiplying the row must be included in $h_j$. The example concerns a fixed resolution $R$. Shrinking $R$ to the lattice spacing changes the bound. [Physical field, gauge row and loop convention, equations (10)–(15)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/stage35_20261124/sources/physical_resolution_transfer_bound.md#L153-L294)

For $r\ge1$, write $W_{a,P}^{(r)}(F)$ for the original normalized coefficient of the ordered $r$-point product of $H_j\lambda_{\rm phys}$, tested by the scalar $F(t_1,x_1,\ldots,t_r,x_r)$. The grid sum has measure $a^{4r}$, and $\lambda_{\rm phys}=a^{-3/2}\lambda$. $P$ denotes the physical periods. The gauge factors of all rows are evaluated on one history. At coinciding times, apply the joint Berezin insertion map to the entire polynomial with its Grassmann ordering. For a fixed tuple of times and separable spatial test $\prod_j u_j(x_j)$, its slice-smeared coefficient, with $a^{3r}$ already included, satisfies

$$
 |W_{\boldsymbol t}(\otimes_j u_j)|
 \le c^r\prod_j h_j
         \left(a^3\sum_{x\in Q}|u_j(x)|^2\right)^{1/2},
 \qquad c=\sqrt{2/(1+m_-)}.                                      \tag{1}
$$

If all times are distinct, use $c_0=(1+m_-)^{-1/2}$ in place of $c$. At a slice the normalized coherent rows have Gram matrix ${\rm diag}(B_m^{-1},(B_m^{-1})^T)$, $B_m\ge(1+m)1$. Normal ordering the full coincident polynomial costs at most $2^{r/2}$ for $r$ rows. On the physical Gauss space the intervening positive powers $T_{\rm W}^n$ have Schatten $N_t/n$ norm $Z^{n/N_t}$, with $\sum n=N_t$. Their product cancels exactly the signed thermal denominator. The finite identity integrates the complete source minors on all gauge histories, including zero-Pfaffian configurations, background signs and saturation. A quotient conditioned separately on a topological sector would require a separate denominator. [Original signed trace dictionary, sections 4–5](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dca73e7869c364b5a1a712f1da1ce65a6974ef6a/n1/research/stage25_20261124/source_transfer_theorem.md) · [Exact Gram matrix and sharper constants, equations (4)–(11)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/team_20261124/c14/canonical_source_metric_20261125/proof.md#L93-L205)

## A finite-order seminorm with no time derivatives

Set $d=3(r-1)$, $s=\lfloor d/2\rfloor+1$ if $r>1$, and $s=0$ if $r=1$. Fourier expand the first $r-1$ spatial arguments on the **fixed physical cube** $Q$, after periodic extension by zero near its boundary. For each physical time tuple and last spatial argument $x_r$, use normalized Haar volume on $Q^{r-1}$ and frequencies $k\in\mathbb Z^d$, so that the modes have modulus one. Define
$$
 p_s(F;\boldsymbol t)=\sup_{x_r\in Q}
  \left(\sum_k(1+|k|^2)^s
              |\widehat F_{\boldsymbol t}(k;x_r)|^2\right)^{1/2},
 \quad S_{d,s}=\left(\sum_k(1+|k|^2)^{-s}\right)^{1/2}.
                                                                    \tag{2}
$$
For $d=0$ the sum has one term and $S_{0,0}=1$.
The sum defining $S_{d,s}$ is finite because $2s>d$ for $d>0$.
Parseval and the multinomial expansion identify this finite-order test seminorm. They express its squared Fourier sum as the sum of the normalized squared $L^2(Q^{r-1})$ norms of
$(D/(2\pi))^{|\alpha|}\partial^\alpha F$, with coefficients
$s!/((s-|\alpha|)!\prod_i\alpha_i!)$, $0\le|\alpha|\le s$.
Derivatives apply only to the first $r-1$ spatial variables. In particular
$$
 p_s(F;\boldsymbol t)\le
 [1+d(D/(2\pi))^2]^{s/2}
 \max_{|\alpha|\le s}\|\partial^\alpha F(\boldsymbol t,\cdot)\|_\infty .
                                                                    \tag{3}
$$

Restrict each Fourier factor to $Q$ on the lattice, and extend it by zero outside $Q$. The product expansion is exact on the chart and zero elsewhere. Let $V_0=(D+a_0)^3$. At most $V_0/a^3$ spatial sites occur per factor, even for a translated grid. Apply (1) to each Fourier term. The first $r-1$ row norms cost at most $V_0^{(r-1)/2}$. For the remaining row use weighted Cauchy–Schwarz in the frequency sum *before* estimating the site count.
$$
 \begin{split}
 \sum_k\left(a^3\sum_{x_r\in Q}|\widehat F(k;x_r)|^2\right)^{1/2}
 &\le S_{d,s}
  \left[a^3\sum_{x_r\in Q}\sum_k(1+|k|^2)^s
                  |\widehat F(k;x_r)|^2\right]^{1/2}\\
 &\le S_{d,s}\sqrt{V_0}\,p_s(F;\boldsymbol t).
 \end{split}                                                       \tag{4}
$$
The sum of spatial row costs is finite. This justifies the expansion inside the finite-lattice observable without forcing discrete-grid orthogonality or assuming the frequencies are below a lattice cutoff. With $A=S_{d,s}V_0^{r/2}\prod_j h_j$, the resulting distribution bounds are
$$
 \boxed{
 |W_{a,P}^{(r)}(F)|\le
 A c^r a^r\!\sum_{\boldsymbol t\in(I\cap a\mathbb Z)^r}
                  p_s(F;\boldsymbol t)
 \le A c^r(T+a_0)^r\sup_{\boldsymbol t}p_s(F;\boldsymbol t).}
                                                                    \tag{5}
$$
Grid translations are allowed. For $r=1$ one can use $c_0$. The one-row odd coefficient vanishes by fermion parity. Equation (5) applies at every fixed degree and to every coefficient of a finite tagged list belonging to this chart. It bounds the full signed response to nonseparable joint tests. The earlier product-row estimate and its projective completion supply (1). For scalar or finitely many tensor test components use the sum of (5) over those components.

For $r\ge2$, the sub-sum in the exact observable over tuples with $|t_i-t_j|\le\eta$ for at least one $i<j$ has absolute value at most
$$
 A c^r {r\choose2}(2\eta+a)(T+a_0)^{r-1}
                \sup_{\boldsymbol t}p_s(F;\boldsymbol t).          \tag{6}
$$
For a specified pair, after fixing the first time there are at most $2\lfloor\eta/a\rfloor+1$ choices for its partner. The proof of (5) bounds the sum over any such tuples by their count. In particular the exact time coincidences cost $O(a)$, uniformly in the periods. They were included using the joint map. For a test supported within this time band, (6) is a bound for the whole functional. In the inner cutoff limsup the first bound in (5) improves to
$$
 \limsup_{a\downarrow0}|W_{a,P}^{(r)}(F)|
 \le A c_0^r\int_{I^r}p_s(F;\boldsymbol t)\,d^rt ,
                                                                    \tag{7}
$$
by the distinct-time bound, (6) at $\eta=0$, and Riemann convergence of the continuous seminorm for a smooth $F$. The same bound holds for the outer limsup as all physical periods grow. In particular any resulting distribution on this chart acts continuously for this $L^1$-in-time spatial-test norm. It has no additional term concentrated on a time diagonal. Neither (6) nor (7) licenses replacing a coincident *composite source* by the product of two independent row tags.

No common interacting critical mass trajectory, field renormalization factor, inner continuum limit, or unique outer limit is assumed or proved in (5)–(7). If the prescribed mass-tuned histories stay within the admitted mass range and supply the asserted row bounds, the same inequalities hold on those histories. Temporally dressed colored factors, shrinking-radius curvature, fine scalars and general contact insertions remain outside (1). The cutoff-first bounds here give no common hierarchy on those larger charts.

## Equal-time gauge singlets made of transported colored rows

There is a second physical chart with more than one colored row in a single invariant insertion. Let $g=1,\ldots,b$ label groups and let $k_g\ge1$ with $\sum_g k_g=r$. Each group has one time $t_g$, one root on that slice, and $k_g$ independent spatial endpoints $x_{g\ell}$. The root may be fixed as a function of the slice and cutoff. For the factorized spatial estimates below, it is independent of the endpoints. For each leg, let $H_{g\ell}^{i}(t_g,x_{g\ell};U_{t_g})\lambda_{\rm phys}(t_g,x_{g\ell})$ transform in a fixed finite-dimensional representation at that root, with index $i$. The row norm of component $i$ is bounded by $h_{g\ell i}$ uniformly in the compact spatial links. Each component can depend on its endpoint and all spatial links of that slice. A fixed invariant tensor $\tau_g$ contracts the group indices. A bounded invariant scalar multiplier may depend on the slice links, time and fixed root, independently of the separately summed spatial endpoints. Include its supremum in the group cost
$$
 L_g=\sum_{i_1,\ldots,i_{k_g}}
       |\tau_{g,i_1\ldots i_{k_g}}|\prod_{\ell=1}^{k_g}h_{g\ell i_\ell}.
$$
The full group polynomial is gauge invariant for every endpoint tuple. Require embedded spatial paths in the chosen physical charts for the local interpretation. One example uses three adjoint gluinos with fixed unit spin polarizations and three prescribed spatial paths from their respective endpoints to the root. The adjoint parallel transports are orthogonal, and the invariant tensor $\epsilon_{ijk}$ has six unit-modulus nonzero components. Thus $L_g\le6$, regardless of the number of links in each path. Bounded spatial gauge coefficients carried by full spin-color rows may also be included with their actual costs. All original Majorana components enter the fiber map; polarizations specify the external test. Within the group the single-time sign for a chart translation through the antiperiodic seam is $(-1)^{k_g}$.

For a scalar joint kernel $F(t_1,\ldots,t_b;x_1,\ldots,x_r)$ the physical measure is $a^{b+3r}$. The fields are $a^{-3/2}\lambda$ at all $r$ endpoints. This is an observable with **one time integration per group**, including when $k_g>1$. Consider a Fourier tensor term in the spatial endpoints, and fix the $b$ times. At each occupied time form the entire ordered Grassmann polynomial of all groups occurring there, with their invariant contractions. Estimate its complete fiber image by linearity and the coincident-row bound (1) on the full Fock fiber *before* restricting to the Gauss space. This step may estimate the norm of an individual colored component in the fiber. The sum contracted by all $\tau_g$ is covariant under the simultaneous gauge action and hence defines a physical operator. At different occupied times, only these **complete invariant operators** enter the physical thermal trace and its Schatten estimate. At coinciding group times their complete joint Berezin image is used once. In particular no colored intermediate trace enters the numerator. All signs and lower-degree contacts internal to a group are retained in its polynomial.

With $d,s,p_s,S_{d,s}$ as in (2) on the $r$ independent spatial positions, put $A_{\rm G}=S_{d,s}V_0^{r/2}\prod_g L_g$. Equations (1) and (4) now give
$$
 |W^{\rm G}_{a,P}(F)|\le A_{\rm G}c^r a^b
           \sum_{\boldsymbol t\in (I\cap a\mathbb Z)^b}p_s(F;\boldsymbol t)
 \le A_{\rm G} c^r(T+a_0)^b \sup_{\boldsymbol t}p_s(F;\boldsymbol t).
 \tag{8}
$$
Here $p_s$ takes a supremum over the last spatial position and treats only the $b$ group times as parameters. The proof applies to nonseparable joint kernels and keeps all finite source degrees in this grouped algebra. If $b_1$ groups have just one row, the factor on distinct group-time tuples improves to $c_0^{b_1}c^{r-b_1}$. For $b\ge2$, the strip of width $\eta$ about any of the **inter-group** time diagonals costs at most $A_{\rm G}c^r{b\choose2}(2\eta+a)(T+a_0)^{b-1}\sup p_s$. Consequently the cutoff-first estimate (7) holds with $A_{\rm G}c_0^{b_1}c^{r-b_1}\int_{I^b}p_s\,d^bt$. For $b=1$ the bound follows directly from the time sum, and there is no inter-group diagonal. An intra-group time coincidence is part of the source definition and contributes with its full coefficient. The bounds apply to smooth kernels of the independent spatial endpoints. A cutoff-dependent spatial delta imposing coincident endpoints need not have bounded $p_s$. A temporal Wilson line between two groups would also leave the class of same-slice operators.

## Why lower-degree local subtractions do not repair the fiber norm

Take a nonnegative scalar test $j(t,x)$ smooth with compact physical support. On one time slice put $\delta=a\,{\rm diag}_x j(t,x)$, repeated on all six coherent spin-color modes per site. This is the prescribed local spacetime mass-source scaling, including the time integration weight. Set $A_m=B_m^{-1/2}\delta B_m^{-1/2}$, with eigenvalues $\alpha_i\ge0$. In the source-independent polar Fock frame the normalized slice with mass tag $u$ is
$$
 \det(1+u A_m)\,\Gamma[(1+uA_m)^{-1}]
    =\prod_i(1+u\alpha_i h_i),                                    \tag{9}
$$
where the commuting projections $h_i=1-c_i^\dagger c_i$ detect holes in an eigenbasis. The identity holds polynomially, including $u=0$. It follows by evaluating on an exterior occupation basis. The coefficient $M_k=[u^k]$ includes all $k$-fold contacts of this scalar source in its exponential convention. A reversal of the mass-tag sign multiplies $M_k$ by $(-1)^k$ without changing the distance below. [Exact polar source map and mixed coefficient norms, equations (4)–(6a); physical mass scaling, equation (18)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/team_20261124/c14/canonical_source_metric_20261125/continuation/bilocal_sources/spatial_kernel_sources.md)

Fix $k\ge1$ and a gauge configuration. Let $L$ be the normalized same-slice Berezin image of any Grassmann polynomial of degree at most $2k-2$, with arbitrary configuration-dependent coefficients, including constants. In the frame of (9) it is a polynomial in the canonical creators and annihilators of degree at most $2k-2$. Indeed the normal-ordered Berezin map sends each coherent row to the corresponding linear half-conjugated row, which in this polar frame is a $B_m^{-1/2}$-transformed annihilator or its adjoint. Reordering preserves the degree bound and can add lower-degree terms. The one-particle unitary diagonalizing $A_m$ preserves it as well. The frame is independent of the mass tag.

Use the product state on the complete fiber Fock space assigning each hole probability $p\in[0,1]$. It is only a norm test for the fiber operator. Its expectation of $M_k$ equals $e_k(\alpha)p^k$, where $e_k$ is the elementary symmetric polynomial. Its expectation of $L$ is a polynomial $q(p)$ of degree at most $k-1$. To see this, put $L$ in normal order. A monomial with nonzero diagonal expectation has identical occupied sets of creators and annihilators. At most $k-1$ modes occur. Their independent occupation indicators have expectation a polynomial of the indicated degree. Contractivity of the product state thus gives
$$
 \boxed{\quad
 \|M_k-L\|_{\rm fiber}
 \ge\max_{0\le p\le1}|e_k(\alpha)p^k-q(p)|
 \ge 2^{1-2k}e_k(\alpha).\quad}                                   \tag{10}
$$
For the last inequality, take real parts and compare the monic polynomial with $2^{1-2k}T_k(2p-1)$, for $T_k$ the Chebyshev polynomial. A strictly smaller supremum would force their degree $(k-1)$ difference to alternate signs at $k+1$ extrema and have $k$ roots. If $e_k=0$ the lower bound is immediate. Taking $L=0$ gives the upper bound $e_k(\alpha)$, attained on the empty occupation. The power of the local cost is therefore sharp up to constants depending on $k$. At $k=1$ the minimax error is attained by the midpoint scalar. The established first-coefficient whole-torus obstruction is the special case of constant smearing. Equation (10) applies on compact supports and to all lower-degree subtractions at every fixed coefficient order. [First-coefficient and gauge-scalar obstruction, equation (14)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/team_20261124/c14/canonical_source_metric_20261125/proof.md#L210-L269)

Because $B_m\le(m+7)1$, the eigenvalues of $A_m$ agree with those of $\delta^{1/2}B_m^{-1}\delta^{1/2}\ge\delta/(m+7)$. Ordered-eigenvalue monotonicity gives $e_k(\alpha)\ge e_k(\delta)/(m+7)^k$. On a cube with $n_a$ sites where $j\ge j_0>0$,
$$
 \|M_k-L\|_{\rm fiber}\ge
 2^{1-2k}{6n_a\choose k}
           \left(\frac{a j_0}{m+7}\right)^k.                       \tag{11}
$$
For a fixed physical cube, $n_a\asymp a^{-3}$. On a compact mass interval the lower bound grows as $a^{-2k}$, already at fixed physical period. The matching upper power follows from $e_k(\alpha)\le(\operatorname{Tr}A_m)^k/k!$, $B_m\ge(m+1)1$, and the compact support and boundedness of $j$. Without the time weight $a$, the corresponding fixed-time physical source has cost of order $a^{-3k}$. The spatial cube may be embedded at arbitrarily large periods. None of these estimates changes the boundary conditions or excludes a background sector.

Equation (11) obstructs the route that takes complete fiber operator norms before the physical gauge and time trace. A norm-testing state in a fiber need not be the thermal Gauss state. The thermal expectation of the renormalized scalar remains open. Correlations between times, same-degree mixing, or estimates in a weaker norm may change its price. For the full D10 hierarchy those physical estimates are still required.
