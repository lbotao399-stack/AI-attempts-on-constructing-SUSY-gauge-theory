# Interacting SQCD at finite heat length has a positive partition function

Here is a nonperturbative result about the **finite-heat action** of [Heat action (1)–(4)](heat_action.md). Its gauge-dependent determinant is part of the measure. We prove reflection positivity **and strict positivity** without a small-coupling assumption. A positive norm representation by itself could give zero. A sequence of open-slab estimates supplies a uniform lower bound. The argument works for other real modules, adjoint chiral fields, coupled factors and many superpotentials.

## 1. Statement

Use even sides $n_1,\ldots,n_4\ge2$, volume $\mathcal V=\prod n_i$, probability Haar on links and Lebesgue measure on the real scalar coordinates. Write $W$ for the single plaquette weight, $w_0=\int W(g)\,dg>0$, and $Z$ for the **undivided** empty integral. The weights and onsite interactions satisfy the assumptions of Heat action section 1. Put $r$ for the total real color dimension of the spinors including the adjoint, $u$ for the diagonal matrix of their heat lengths on color, and $\mathcal M(\phi)$ for the positive-chirality mass matrix of (2) there. Define
$$
 \begin{split}
   z_*={}&e^{6\operatorname{tr}u}
       \int_{\mathbb C^n}\exp(-V_s(\phi)-8\|\phi\|^2)
           \left|\det(1+e^{-6u}\mathcal M(\phi))\right|^2
                                              \,d^{2n}\phi .
 \end{split}                                                         \tag{1}
$$
All quantities in (1) are from **one site**. Suppose the determinant is nonzero on a set of positive scalar measure. In particular this holds for a polynomial finite potential and $\mathcal M(0)=0$. The latter includes the SQCD gauge Yukawa interaction at any coupling and homogeneous cubic superpotentials. With no scalars use the value of the integrand.

**Theorem.** The action has reflection-positive unnormalized moments on the gauge-invariant open-half algebra in each of the four axes. The reflection is order reversing with the spin and contact conventions of [Plane (3)](../overlap_gram_plane_dec25.md); the scalar coefficients are conjugated and reflected. The finite vacuum obeys
$$
             0< (w_0^6 z_*)^{\mathcal V}\ \le Z\le C^{\mathcal V},
                                                                    \tag{2}
$$
where $C<\infty$ depends only on the fixed local data, including the finite heat lengths. In particular a normalized positive reflected form exists. The estimate concerns the coupled integral. At a given gauge and scalar configuration we have not assumed a positive interacting Pfaffian. It is not necessary to insert an absolute value or to double the dynamical matter.

For a nonsingular mass with $\mathcal M(0)\ne0$ it suffices that $1+e^{-6u}\mathcal M(0)$ be invertible. This includes the usual nonnegative real common mass. One may also use different real gauge-invariant onsite potentials with (4) there. We make no claim of normalizability of the unstabilized massless scalar model with commuting flat directions.

## 2. The cut

Use the exact heat ket (5) in Heat action. First work in fields $L$ in that formula. Its map $L\mapsto iX$ is a multiplicative map from the exterior algebra, since the entries of $X=P_+J a^\dagger+P_-a$ anticommute. The onsite factor (2) there becomes
$$
             \exp\!\left[-X^TC
                     (P_+\mathcal M+P_-\overline{\mathcal M})X/2\right].
$$
It is even, factors over sites and has the required reflection property. In fact $\Theta_p X=i C\gamma_4 X$ in the time frame of Plane. The real matrix $S=C\gamma_4$ satisfies $S^T C S=-C$, interchanges the chiralities and conjugation exchanges the coefficients in the two mass blocks. These two signs from $i^2$ and the spin pairing cancel. On matched sites the entire factors are carried to one another. The potential and the interior scalar kinetic terms are real reflection pairs. The gauge transport of the matter fields is in the complexification of the real representation. Reflection of a polynomial in $\phi,\bar\phi$ means complex conjugation of its value on the reflected real integration variables. These observations include orientations at which the site action is complex.

For a positive and negative row separated by one time step, use the three types of boundary coordinates below.

1. For each tangential link use the Hilbert span of $k(U)$ with $\langle k(U),k(V)\rangle=W(U^{-1}V)$, as in [Component reflection (4)](component_reflection.md). Changing endpoint frames gives a unitary action on this span. For arbitrary crossing links the plaquette weight is the inner product with the frame change in its second argument, taking the temporal transport from the positive to the negative row. This follows by writing the product around the face, using centrality and inversion. The vector
$$
                    e_{\rm g}=w_0^{-1/2}\int k(V)\,dV
$$
is a unit vector invariant under both endpoint actions and has inner product $\sqrt{w_0}$ with every $k(U)$.
2. For the real scalar coordinates at a site use
$$
          h(v)=e^{-\|v\|^2}\bigoplus_{j\ge0}
                       \sqrt{2^j/j!}\ v^{\otimes j}.
$$
The inner product on real arguments is $e^{-\|v-w\|^2}$. The color transport is orthogonal on real coordinates, so the boundary action is unitary and inserts the actual scalar hopping. The invariant vacuum component $e_{\rm s}$ has coefficient $e^{-\|v\|^2}$.
3. For the crossing terms in the spin heat kernel use the layer approximation of Plane section 3 with the two channels and their identity choices. The entry and AP exit signs and the orthogonal crossing matrices are exactly those in Component reflection (5), now with **all** real colors. A channel from block $b$ receives $\sqrt{u_b/l}$ on each side in $l$ layers. On each boundary the all-identity string $e_{\rm f}$ is a unit invariant vector. The other strings transform by tensor products of the real crossing representations. Both creation and annihilation channels carry these same orthogonal matrices.

In this proof leave the temporal links at the cut **integrated**. On the tensor product of all three kinds of boundary coordinates on a cut, the integral is the orthogonal projection onto invariants of the product of site gauge groups of that row. Indeed each temporal link acts in all corresponding tensor slots with the same matrix, or its inverse according to orientation. With the row taken from positive to negative one uses a group action, as in Component reflection section 2. The Haar law for its inverse gives the same projection. This handles $G$ itself even when disconnected. The projections for the two cuts act on different tensor slots even at side two. In particular no change of variables fixing both links incident on the same two vertices is needed.

The spin interior and the signs of reflected products follow from Plane (3)–(6). At a finite number $l$ of layers, the kernel is a sum of products of reflected and ordinary half-operators with inserted boundary matrices. This uses the disjoint-half identity $[Y,Z]_p[Y',Z']_q=[YY',ZZ']_{(p+q)\bmod2}$, including for two channels incident on the same row. The two half-expectations are conjugates on reflected data, with matching nonzero total parities. On integration of the interiors one obtains an inner product of the projected half vectors. Their boundary spaces can depend on $l$. The layer estimates at fixed lattice converge uniformly in the gauge data. The remaining onsite expressions are bounded by products of polynomials times the scalar weights, integrable by (4) of Heat action. One may therefore take the limit in every entry. For independent auxiliary and unsummed words use Heat action (6) **on each half including its Yukawa vertices**, which preserves the reflected factorization. This proves the first assertion. The argument also works on an open time slab with just one cut, using the entry channel only. In that case delete the hops around the open ends and keep the diagonal $3\Gamma$ of the Wilson matrix unchanged.

## 3. Opening a circle and shortening the slab

Let $e$ be the tensor product of the three unit boundary choices above, over all their positions. It is in the invariant subspace for that cut. The corresponding cap on one open end is
$$
          b(\phi)=(\sqrt{w_0})^{m_{\rm tan}}\,
                       \exp(-\textstyle\sum_{x\text{ in row}}\|\phi_x\|^2),
                                                                    \tag{3}
$$
where $m_{\rm tan}$ counts the tangential links in that row. No spin hopping remains through that end. Use the same transverse box and fixed couplings throughout this section. For a slab of $j\ge1$ time slices let $L_j$ be its unnormalized open integral with (3) on **both** outer rows, including both caps when $j=1$. Use paired Fock orientation directly. Put $L_0=1$. Write $Z_{2p}$ for the uncut time circle of $2p$ slices.

For all integers $p\ge1$,
$$
               Z_{2p}\ \ge L_{2p}\ \ge |L_1|^{2p}.                  \tag{4}
$$

* To prove the first inequality, keep the entry projection and on the AP exit replace the boundary projection by the projection onto the unit vector $e$. This decreases the squared norm. The tangential links and scalar variables at the two ends get precisely (3). Every exit layer uses the identity string, and the order of the remaining layers is unchanged. The remaining expression converges to the open $2p$ integral. This is one inequality at each number of layers followed by a limit. In particular $L_{2p}\ge0$.
* For an open slab split it into parts of $s$ and $t$ positive lengths, reflected from the cut and with (3) at the outer ends. At fixed $l$ use the **same** boundary space and projection for all lengths, since the transverse sizes, speeds $u_b/l$ and crossing rules agree. The half vectors $v_{s,l},v_{t,l}$ include one end cap each. Their inner product tends to $L_{s+t}$. This does not require equal lengths. In the factorization the negative interior of length $s$ supplies the conjugate of the reflected vector of length $s$, and the positive interior of length $t$ supplies its own vector. With $s=0$ use $e$ itself. Pairing that vector gives the other end cap and the identity choice in the crossing, hence the limit $L_t$. The common space construction also uses paired orientation when a partial box has odd volume. Thus $(L_{s+t})_{s,t\ge0}$ is a positive Hankel kernel.
* It follows that $L_2\ge |L_1|^2$ and $L_{2j}^2\le L_{2j-2}L_{2j+2}$ for $j\ge1$. If $L_2>0$ the successive positive ratios of the even terms are nondecreasing, starting at $L_2$. If $L_2=0$ then $L_1=0$. This proves (4) in either case.

The use of the open circle projection in the **first** inequality is useful. Keeping only a single scalar product with both ends already capped would give a bound by $|L_p|^2$, which would not suffice by the even-ratio argument at odd $p$.

## 4. The one-site calculation and completion of the bounds

Apply (4) successively in all four directions. After shortening to a single row there is no hopping in the eliminated direction. The remaining system has the original spin components and diagonal $3\Gamma$, all the tangential hops, and the two scalar and gauge cap factors. With the next active direction as time it has exactly the reflection argument of section 2. Indeed the spin basis may be rotated by a proper signed permutation, with the absent direction still absent after relabeling. The onsite matrices commute with proper spin rotations. No small-gap estimate on a lower-dimensional Wilson kernel is required.

Each removed direction contributes $e^{-2\|\phi\|^2}$ per remaining scalar and $w_0$ per remaining tangential link in the one-row expression. Counting after the exponents $2p$ in (4), the total number of powers of $w_0$ is $(3+2+1)\mathcal V$. At the site that remains after four applications the scalar potential is $V_s+8\|\phi\|^2$ and the Wilson kernel is $3\Gamma$ on each spin copy. Directly the ket there is a product of pairs
$$
       \prod_b (|0\rangle+e^{6u_b}|12\rangle)_+
                 (|0\rangle+e^{-6u_b}|12\rangle)_-
$$
with one factor per color, using $u_b$ for the corresponding block. With (2) of Heat action the paired matrix element is
$$
             e^{6\operatorname{tr}u}\,
                      |\det(1+e^{-6u}\mathcal M)|^2 .                \tag{5}
$$
For example, expand over the plus pairs supplied by the mass rather than the filled ket. For a set $I$ its coefficient relative to the filled term is
$\det\mathcal M_{II}\prod_{i\in I}e^{-6u_i}$. Indeed for a symmetric $M$ the Pfaffian of the spin pair form with matrix $M$ in paired order is $\det M$, by grouping the first and then the second spin coordinates and including the grouping sign. The two $J$ rotations of the plus operators preserve this sign as in [Local mass norm (2)](local_mass_norm.md). On the minus pairs the same expansion removes occupied pairs and gives the complex conjugate determinant. This proves (5), also at singular onsite mass. It gives (1) and the lower bound of (2). The integral is positive under the stated nonvanishing hypothesis.

For the upper bound, each gauge weight is bounded, the original scalar hopping weights are at most one, and the onsite spin operator has norm bounded by a fixed polynomial in $1+\|\phi_x\|$ by finite exterior degree. The initial vector has norm $2^{r\mathcal V}$, the bra norm one and the heat operator has norm at most $\exp(4r\mathcal V \max_b u_b \max_b\|H_b\|)$. The last kernel norm is bounded uniformly in the size by its finite hop sums. Integrating the polynomial with (4) of Heat action proves the upper bound. This also supplies exponential upper bounds for any fixed number of local polynomial markings, with the corresponding additional site moment costs. These bounds alone are extensive estimates, not uniform bounds on the normalized marked functionals.

## 5. Checks and limitations

[The slab checks](check_heat_positive.py) integrate scalar variables by a finite Gaussian moment formula in dimensionally reduced tests with quadratic onsite potential. Keep only direction 4. Then the two spin copies in each chirality are identical in the kinetic operator. After the contact cancellation the spin ratio to the empty free reading is
$$
           \det(1+G M),\qquad G=D_{u,\rm red}^{-1}-1 ,
$$
where $M$ acts by the onsite positive and negative mass blocks on one spin copy. This follows by squaring the Pfaffian ratio, using the Schur determinant identity with the two identical kinetic copies, then taking the polynomial root fixed at $M=0$. It is also compared with the full oriented skew matrix in the charged test. In a scalar-only Gaussian with covariance $B$ the equal holomorphic and antiholomorphic monomials in the determinant expansion integrate to permanents of the corresponding submatrices of $B$ times the empty Gaussian integral.

The first tests use one neutral field with linear mass, and a real sign representation with quadratic mass. In each, the open Hankel matrix through length six has positive spectrum. The last uses the actual gauge Yukawa matrix for an abelian charged pair, with scalar potential $1.7\,\|\phi\|^2$ in place of the D potential. At two sites and $u=0.09$, $y=0.81-0.2i$, dividing by $L_1^2$ gives $L_2/L_1^2\simeq1.196035$. The periodic averages over 16 and 32 evenly spaced holonomies both give $Z_2/L_1^2\simeq1.558920$. This is a numerical quadrature comparison for a continuous circle. [Heat action checks](check_heat_action.py) use all centered source words on small quaternionic blocks, the Ward variation and the full skew matrix in (5).

This proof supplies a finite nonperturbative SQCD prescription with reflection positivity for all the stated couplings. It changes the heavy gauge term, keeps explicit chiral and SUSY defects, and allows onsite masses and scalar counterterms. It gives neither exact lattice supersymmetry nor by itself the required cutoff-uniform estimates for an interacting supersymmetric continuum limit.
