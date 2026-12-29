# BV in infinite lattice volume at fixed heat length

We give two versions of the result. With [one extra spinor](heat_lift.md) it includes independently marked products of all the equations at **every finite heat length**. After exact elimination it includes the weighted Ward and consistency equations at every such length. We specify a sufficient range in which even the separate logarithmic terms of the eliminated action have convergent products. This distinction matters for testing the same coefficient twice.

## 1. Data and statement

Use the pure or SQCD action of [Heat action](heat_action.md), the hypotheses of [Local limit](heat_local.md), and (1) of [the lift](heat_lift.md). Require the collar lemma of [Centered BV section 6](centered_bv.md) for the single plaquette weight $W$ when using products of logarithmic derivatives. This holds for the smooth cap (1) of [Regulator](regulator.md) and for smooth strictly positive weights. We write $\widehat\rho$ for the entire scalar-valued superdensity relative to the reference measures, **before** $\xi$ integration. Thus
$$
  \widehat\rho=
   \left(\prod_p W(U_p)\right)e^{-S_s}
                 \exp(A-\chi^T C\chi/2+\mathcal Y),\quad
  \rho_u=\int d\xi\,\widehat\rho,
                                                                    \tag{1}
$$
where $A$ is the exponent in Lift (1). Let $K=uH$ and $E=\exp(2K)$. All bare data are fixed, including the finite nonzero couplings used in the transformation table. Ordinary local tests are polynomial words with smooth link coefficients and polynomial growth in the scalars, also for their finitely many derivatives in use. The test need not be a gauge singlet for the estimates.

First use formal ghosts on sites with the lift of [Profiles](profiles_bv.md). In particular $c$ is the odd gauge ghost, $z$ the commuting four-component SUSY ghost and $\tau$ the odd translation ghost. In addition to the fields of [Matter BV section 4](matter_bv.md) set
$$
 \begin{gathered}
    s\xi=c\cdot\xi,\quad Q_z\xi=P_\tau\xi=0,\quad
    s c=c^2,\quad s z=0,\quad s\tau_x^\nu=2 z_x^TC\gamma_\nu z_x,\\
    \widehat H_{\rm BV}=\sum_i(-1)^{p_i}q_i^*s q^i
                        +\tfrac12\sum_{\eta,x}
                                     \theta_{\eta,x}^TM_{\eta,x}\theta_{\eta,x}.
 \end{gathered}                                                     \tag{2}
$$
Here $c\cdot$ is the appropriate action in each real color space. Use the full physical table there, including both auxiliary and principal spinor slots, link endpoints and actual interactions. The quadratic tensors are $4(\Gamma z_x)(\Gamma z_x)^T$ on the gluino and $-8(z_{x,+}z_{x,-}^T+z_{x,-}z_{x,+}^T)$ on the matter spinors. The source for $\xi$ has no such term. For the pure case omit the matter entries. More general onsite mass matrices and potentials can also be used with a specified local field variation, keeping its full variation in the anomaly. Claims about agreement with the classical SQCD transformation use that theory's data.

**Theorem.** Take any sequence of even rectangular boxes with minimum side tending to infinity, and a common local-limit subsequence as in Local limit. Fix a finite list of sites, links, tests and source coefficients, with arbitrary repetitions. In addition one can insert, as independent entries of the ordered product,

* any positive-order derivative of $\log\widehat\rho$ with specified coordinate labels, using left odd derivatives and invariant link frames,
* the local coefficients of $s$, its square, the profile Ward terms and the master defect relative to $\widehat\rho$, and their fixed further derivatives.

All the resulting normalized functionals converge on this same subsequence. Their marginals on fixed boson windows converge in total variation with polynomial weights, including any fixed derivatives under the assumptions above. They obey the weighted BV equation, its consistency equation, all the equations by parts and the induced contact identities. They are uniformly bounded on arbitrary translates of the fixed list. The rigid specialization is explained in section 4.

These assertions are coefficientwise. A product of marked equations here first uses the common weight **once**. At a zero of the gauge weight it uses the smooth weighted extension in the collar lemma. A derivative on the vacuum-integrated Pfaffian or its logarithm is never needed.

## 2. Uniform summability of the insertions

The principal equation and the extra equation are
$$
    \widehat E_\eta=-JP_+\eta+iJ\xi+\partial_\eta^L\mathcal Y,\qquad
    \widehat E_\xi=iJ\eta+J(1+E)\xi .
                                                                    \tag{3}
$$
The gauge part of the spin force at a specified link variation $\delta$ is
$$
                       \tfrac12\xi^T J(\delta E)\xi .               \tag{4}
$$
The contact equation uses $-C\chi+\partial_\chi^L\mathcal Y$. In (3) and (4) all entries involving more than a fixed neighborhood occur in $E$ or its derivatives. A scalar derivative also hits the scalar part, including the kinetic terms. A link derivative includes the gauge and hopping forces. The same list suffices after further fixed derivatives, because the field coefficients in (2) have bounded range. The lift keeps no extra $\log\mathcal C_u$ term.

Here are estimates independent of the volume and of the placement of the list. Put $b=\max_b u_b$ and let $A_0$ denote $A$ of [Sparse measurements (1)](heat_sparse.md). Expand $E$ in paths using $(2K)^l/l!$. The sum of bounds on the matrix factors of a path of length $l$ starting at a given site, including all choices of the path, is at most $(22b)^l/l!$. Use submultiplicativity in spin and unitarity of the real transports. This holds for a fixed end as well. Each differentiated hop introduces bounded matrices with a constant depending on its derivative order and the fixed representations. With $j$ specified derivatives the bound costs an additional $C_j(1+l)^j$ by assigning their positions. In (4) with two summed ends there is always at least one specified link hit. Fix its position and orientation, then sum paths on either side from that link. This uses the same bound with a polynomial prefactor. The same argument covers higher derivatives with repeated hits. In (3) one end is fixed, even for the undifferentiated $E$.

Reduce every $\xi$ by Lift (4) at each site, then use Heat action (6). This happens **after** forming the product, so every coincidence contraction is included. A fixed list produces a bounded number of endpoint spin operators, of uniformly bounded polynomial degree in the scalar coordinates. Even when their positions coincide the possible local degrees and operator types are bounded in terms of the list. Every additional coefficient of the path is a bounded function of its actual links. With their values fixed, Sparse measurements (2) costs at most $A_0^{2l}$ for the path, independent of how many other paths meet it. Endpoint costs are fixed constants. Thus the entire product is absolutely summable in the **bounds on the normalized functionals**, using a finite product of series of the form
$$
           C_j\sum_{l\ge0}
            \frac{(1+l)^{j+1}(22 b A_0^2)^l}{l!} .                 \tag{5}
$$
In particular no smallness of $b$, of a coupling or of the total number of insertions is required. One can weight each length by $e^{a l}$ for every fixed $a$ at additional finite cost. This is an estimate after integration of the spin system. Replacing each configuration's Pfaffian by its absolute value is not a step of the proof.

For products containing logarithmic derivatives of $W$, first collect the factors by face. For a marked face write $F_p=W\prod_j\partial^{\alpha_j}\log W$ with the ordered derivatives and the bounded chain-rule coefficients understood. Delete that face in the estimate and pay for $F_p$ as a bounded function of its four links. Uniformly in all boxes the part with $0<W<\epsilon$ then has cost tending to zero since $\sup_{0<W<\epsilon}|F_p|\to0$. This remains true for a fixed number of additional derivatives of the weighted expression. Away from those small-weight sets the insertion can instead be evaluated with the original $W$, using a smooth cutoff on each marked argument. The collar estimate controls derivatives of the weighted terms themselves. One can apply this argument separately to each term of a differentiated density before introducing any small-weight cutoff.

For clarity about the topology, hold the boson window fixed and differentiate its density. The derivative can hit the inserted path factors, the polynomial endpoints, or the weight. In the last case it inserts another derivative of (1), so the same proof, including (4), applies. The sparse estimate for held site and link values gives an integrable product of fixed scalar moments as a majorant on the window. For a finite path truncation the endpoints stay in a fixed larger window and no winding path survives for sufficiently large boxes with a common spin frame there. Equations (4)–(6) of the two lift and heat formulas reduce to local words. At a fixed small-weight cutoff the differentiated terms then converge by Local limit. The small-weight error just proved and the tails of (5) are uniform, also after testing with a polynomial weight of the held variables. This gives the claimed convergence without having to select a new subsequence of integrals with deleted faces. Higher derivatives also give convergence on compact sets in every fixed smooth norm.

## 3. BV and the contacts

Use the coordinate-invariant reference divergence $\widehat\Delta$ of [BV (1)](bv.md), now also on $(\xi,\xi^*)$. On the finite lattice put
$$
 \begin{split}
   \widehat{\mathscr M}
    &= e^{-\widehat H_{\rm BV}}\widehat\Delta
                                      (\widehat\rho e^{\widehat H_{\rm BV}})\\
    &= Q_z\widehat\rho+\sum_A\tau_A(P_A+D_A)\widehat\rho
       -\sum_i q_i^*\widehat\rho\,s^2q^i
       -\sum_{\eta,x}\theta_{\eta,x}^T M_{\eta,x}
                                      \partial_{\eta_x}^L\widehat\rho
       +B_2\widehat\rho,\\
   0 &=\widehat\Delta(e^{\widehat H_{\rm BV}}\widehat{\mathscr M}) .
 \end{split}                                                       \tag{6}
$$
Here $A=(x,\nu)$ in the translation sum, $D_A$ is the clover divergence and $B_2$ the mixed translation term of [Profiles (2)–(3)](profiles_bv.md). For the new field $s^2\xi=0$. Its gauge trace vanishes, and the gauge terms in (1) cancel since $E$ transforms by conjugation. The other new contributions in (6) are precisely the $\xi$ in (3) and the force (4) contracted with the local variations. The verification is the second-order product identity and $\widehat\Delta^2=0$. For example the coefficient of two spin ghosts with all other ghosts zero still gives
$$
      \operatorname{div}\widehat R
            =Q_z(Q_z\widehat\rho)+2\sum_A v_A(P_A+D_A)\widehat\rho,
                                                                    \tag{7}
$$
where $\widehat R$ is [Profiles (5)](profiles_bv.md) using (1) and (3). These equations do not set the finite SUSY breaking to zero.

By the bounds in section 2 one can integrate (6)–(7) against local tests and pass to the limit term by term at specified local profiles. Use a compact scalar cutoff first and then the scalar moment estimates for integration by parts. Berezin differentiation is algebraic and gauge derivatives use Haar divergence. For a fixed finite ghost monomial all contributing labels of the local field lift lie in its bounded halo, together with the prescribed external antifield and test supports. In the single divergence the remaining ghost-only traces are zero or the specified local divergence. The consistency equation follows either from the same coefficient argument or by performing the second divergence in each box. This defines a distributional equation on cylinder tests, without a reference volume form on an infinite-dimensional manifold.

One can keep an extra insertion list in these identities. For a divergence on the **whole product** differentiate each inserted factor in its position, with the left Koszul sign. For example for two even directions $a,b$ in a chart the term differentiated on the weight is
$$
 \partial_a\partial_b\widehat\rho=
   \widehat\rho\big(\widehat E_a\widehat E_b+
                                      \partial_a\widehat E_b\big).
                                                                    \tag{8}
$$
The two terms on the right have limits individually, and similarly at every order and for the graded versions. This is stronger than convergence of a total derivative tested by parts. If using noncommuting link frames retain the supplied derivative order or the corresponding Lie bracket. None of the marked identities involves the inverse of the partition density at a link field.

## 4. Physical pushforward and global ghosts

Restrict $\xi^*=0$, then integrate the extra field. On any density-valued cochain the $\partial_\xi^L\partial_{\xi^*}^L$ term integrates to zero, including at $\xi^*=0$. The remaining derivatives commute with the even fiber integral. In particular
$$
 \begin{split}
 \int d\xi\,(\widehat\rho e^{\widehat H_{\rm BV}})|_{\xi^*=0}
                        &=\rho_u e^{H_{\rm BV}},\\
 \int d\xi\,(e^{\widehat H_{\rm BV}}\widehat{\mathscr M})|_{\xi^*=0}
                        &=\Delta(\rho_u e^{H_{\rm BV}}).
 \end{split}                                                       \tag{9}
$$
The integrated equation is precisely [Heat action (10)](heat_action.md). The derivative of the extra determinant comes from the centered contraction in (3) of Lift, while the product of conditional means gives the derivative of the Schur complement. Both are needed. Products on the left define specific **contact prescriptions** on the right. For example conditional expectation in $\xi$ of the product of two components of $\widehat E_\eta$ is the product of the physical components **plus** the contraction of $iJ\xi$ in both entries. This addition is generally nonzero. An alternative way to write (9) is to retain every derivative of the physical density intact, including all terms in (8) together. Such derivatives at all orders have limits by the theorem or directly by testing local marginals by parts.

More explicitly, with $\mathbb E_\xi$ denoting the algebraic Gaussian in Lift (3), one has
$$
 \begin{aligned}
   \mathbb E_\xi(\widehat E_{\eta_i}\widehat E_{\eta_j})
                   &= E_{\eta_i} E_{\eta_j}-(JB)_{ij},\\
   \partial_a E_b
                   &= \mathbb E_\xi(\partial_a\widehat E_b)
                      +\mathbb E_\xi(\widehat E_a\widehat E_b)-E_aE_b .
 \end{aligned}
$$
Here $B=(1+\exp(2K))^{-1}$, the unhatted equations are for $\rho_u$, and $a,b$ in the second line are even. The first difference is $(iJ)(-BJ^{-1})(iJ)^T$. The second line follows by differentiating the fiber integral before dividing by its result on the weight interior. [The double-variation checks](check_heat_bv.py) evaluate these identities in the external $\eta$ algebra, including the mixed derivative of the matrix exponential.

For global ghosts retain one $z$, one $\tau$ and their own antifields, with $s\tau^\nu=2 z^TC\gamma_\nu z$. On finite boxes the $z_x$ are the signed section of the fundamental box. In the infinite lattice use constant values in the fixed interior frame. For a cylinder polynomial $O$ the field derivations of the lift on $O$ stabilize as soon as its support and stencil are inside the box, including on iteration. The same is true of the bracket of their lifts acting on finitely supported physical antifields. The integrated first Ward term, for example, means
$$
   \left\langle\sum_x Q_{z,x}\widehat\rho,\ O\right\rangle_{\rm norm}
                              =-\omega_{\rm ext}(Q_z O),            \tag{10}
$$
where the pairing divides by the same empty partition function. Each term with stencil off the test is zero by parts. The same convention works for the translation divergence and for successive full divergences by applying their transposes to the test in reverse order. In the spin square the $\tau$-ghost derivative supplies the $2v$ in (7). One may equivalently use compact profiles exhausting the lattice after the integrations by parts. A halo of the original test suffices at each fixed order. The local ghost-antifield slots are not identified by a many-to-one canonical substitution. Use the global lift directly when testing derivatives in global ghost coordinates. This statement does not require absolute convergence of a spatial sum of **separated pieces** of a breaking, or assign a finite value to an extensive untethered vacuum insertion.

## 5. An additional range for separated physical equations

Suppose the local data are fixed as $b$ varies in $[0,b_1]$, and (1) of Positivity is bounded below by a positive constant throughout. For example this holds for SQCD with $\mathcal M(0)=0$ by continuity on compact heat intervals. Take $A_*$ a common bound for the constants $A_0$ in section 2. If
$$
                         11 b A_*^2 < \pi/2,                         \tag{11}
$$
the theorem on independent marks also holds for the **eliminated** physical action without any contact prescription from $\xi$. This includes each of $\partial\log\mathcal C_u$, the kinetic derivative and the physical fermionic Euler factors, as well as the local relative axial breaking (8) of Heat action with one coordinate held. It includes products at coincident and arbitrary separated labels.

Indeed $\tanh z$, $\log(2\cosh z)$ and $\operatorname{sech}^2 z$ have convergent Taylor series in $|z|<\pi/2$. Choose any radius strictly between the two sides of (11). Cauchy's estimate on that circle replaces the factorial estimate for each function by a geometric bound with this radius. For a trace either anchor the trace density at its specified site or use one of the differentiated hops to root it. All base sites of a once differentiated total trace are then included with only the polynomial multiplicity already allowed in (5). A fixed number of further derivatives costs at most another polynomial. This proves the assertion by the same path and small-weight estimates, with one common range for all fixed orders of marking. The displayed condition is sufficient and very restrictive. The lift and (9) do not use (11). We have no conclusion from this absolute path estimate for arbitrary products of the separated physical logarithmic terms at long heat length.

All conclusions are for fixed spacing. The constants in (5) permit large finite $u$ but provide no control of a joint limit with $u$, inverse coupling and physical correlation lengths diverging.
