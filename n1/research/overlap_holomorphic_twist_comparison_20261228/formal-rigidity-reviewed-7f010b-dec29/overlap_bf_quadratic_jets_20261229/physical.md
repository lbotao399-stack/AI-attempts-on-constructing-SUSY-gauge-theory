# A common normalization for both physical arrows

## Conditional result

Keep the original selected massless SU(2) adjoint-overlap theory, four
antiperiodic axes, zero angle, trivial center background and $e=0$. Use
the joint subsequence, full positive and marked trajectory estimates,
local source, stress, charge, running and signed density hypotheses
of the [four-root bridge](../overlap_np_signed_bridge_20261228/np-qO-same-physical-four-root-signed-absolute-bridge-frozen-dec28.md),
including its binding detector scope. All statements here about actual
physical fields are conditional on those inputs.

On separated local insertions there is a **free translation module** with
basis the fixed curvature square, two current components and a gaugino
bilinear. Its one-supercharge differential has the curl and gradient of
[the entire tree-closed quadratic BF sector](quadratic.md). In the specified
moving free readings, both coefficients, including their signs, agree to
relative $o(1)$ with the *same* canonically normalized one-loop parameter.
The comparison extends to each fixed ordered word of these fields at
distinct insertion points. There is no change of the physical fields to
enforce either coefficient. This is a comparison on a subcomplex. It
does not assert an identification of the full physical and twisted algebras.

The [source pins](sources.txt) associate each path to its exact Git blob,
including the older field comparison and the two input charge normalizations.
Throughout, equality of fields means equality with separated spectators.
We center when using the older-field comparison. The current has odd parity,
the highest spin curvature square has zero invariant mean and the scalar
can be centered without affecting its derivative or its single-charge
identity. Derivatives at a marked point act by integration by parts on
that point's compact smooth test.

## 1. Exact action before changing units

Write $a=a_Q>0$ for the translation normalization, $r_A$ for the anomaly
coefficient of Algebra, $q=\mathsf q_-$, $D_i=\partial_{+\dot i}$ and
$$
 O_p=O_{++++},\qquad J_{p,i}=J_{+\dot i+},\qquad G_p=\bar\varphi .
$$
Use Exact curvature square (2), Algebra (13), (33) and the independently
audited relative coefficient theorem (A). With the native undotted
$\epsilon_{+-}=1$ we have $\epsilon_{-+}=-1$. The lower dotted block of
$C^{-1}$ instead has $\epsilon_{\dot+\dot-}=-1$ and its inverse has
$\epsilon^{12}=1$. Consequently
$$
 qO_p=\kappa(D_2 J_{p,1}-D_1 J_{p,2}),\qquad
 qJ_{p,i}=\tau D_i G_p,\qquad qG_p=0,\qquad
 \tau=-2ar_A/3 .                                           \tag{1}
$$
In (33) the term with $\epsilon_{++}$ vanishes, leaving only the term with
$\epsilon_{-+}$. Both $\kappa$ and $r_A$ are nonzero under the hypotheses.
The local flux commutes with differentiation. Indeed choose the same enclosing
shell for all tests supported on a fixed smaller compact, then apply the
identity to each derivative test. This uses no closure claim about all new
polynomial insertions of the higher dimension. Older fields Theorem 2 (10)
and Corollary 3(c) transport the required fixed low slots and their charge
shells. The identical test argument handles their descendants. Keep the
original current in this use of the comparison.

## 2. Independence of the physical derivatives

We prove independence in the separated null quotient, so (1) does not
hide extra relations among these symbols. The argument needs only leading
free estimates. For clarity, we detail why the current divergence does
not remove one of the two directions.

At a Common interior scale $\ell$, write $o,m,z=e^{i\theta_2}$ for the
amplitudes $o_2,m_2$ and phase of the four-root bridge. With color summation
suppressed, the three moving free readings after removing engineering factors
are
$$
 o F_{++}^{\,2},\qquad
 (\sqrt a/2)z F_{++}X_{\dot i},\qquad m X_{\dot+}X_{\dot-}.
 \tag{2}
$$
Here $F,X$ are the **raw** free letters. Each error is little-oh relative
to the displayed nonzero amplitude in its full free coordinate norm. This
uses §§1–3 of the bridge, in particular the estimate
$W_2=o_2W_{++}+o(|o_2|)$ including the other chirality and both cubic
subblocks. It also uses the two-coordinate mass estimate there and the
spin-symmetric current identification. The current factor follows from
$S_{+\dot i+}=2F_{++}X_{\dot i}$ and $c_0=16$ in the LLC benchmark §§2–4.
We do not infer diagonal finite-cutoff mixing. Reflected probes have the
corresponding conjugate leading readings, or one can take normalized linear
combinations in the full low-field test spaces of the short-distance theorem.

Use the separated comparison of Schedule short distance (3),(4),(8),(9),
Theorem 1, with the older comparison just specified. Equivalently use
Short distance (4),(5) and Algebra (6),(7) on the older fixed fields with
their older moving readings. For each fixed derivative list the finite
$C^5$ costs are those of the **differentiated** rescaled profiles. For a
derivative of order $d$ on a field of engineering weight $w$, its moving
amplitude in an unnormalized scaled smear is multiplied by
$\ell^{4-w-d}$. No derivative-uniform remainder is needed.

For displacement $x$ use $R_x=|x|^2$ and the two rows $u_i=x_{+\dot i}$,
$v_i=x_{-\dot i}$ of $t^\mu x_\mu$ in the native frame. In the Pauli
frame of the bridge they are
$$
 u=(-ix_1-x_2,ix_3-x_4),\qquad v=(ix_3+x_4,ix_1-x_2).
$$
They obey $\det(u,v)=R_x$, $D_j u_i=0$, $D_jR_x=2u_j$,
$D_1v_2=2$, $D_2v_1=-2$, $D_i v_i=0$ for each $i$ separately.
The four complex linear forms are independent on the complexification.
After clearing denominators a polynomial identity on real open sets
therefore holds in independent $u,v$.

For a fixed $s=1$ or $2$, the opposite-duality curvature line
$F_{++}(x),\bar F_{\dot s\dot s}(0)$ is
$-16u_s^2/(\pi^2 R_x^3)$ in these units. To check this, extend the two
plane rows $A_{++},B_{\dot s\dot s}$ of the bridge to skew matrices $A,B$.
Differentiate the potential kernel $1/(\pi^2R_x)$ at both ends. Multiplying
by $\pi^2 R_x^3$ gives
$2R_x\operatorname{tr}(AB^t)-8 x^t AB^t x$.
Substitution gives the stated square. The spin line to an opposite-handed
$X_k$ is a common nonzero constant times $x_{k\dot i}/R_x^2$.
Thus the free Wick tests against, respectively, the opposite square, opposite
current with spin $k$ and gauge indices $\dot s\dot s$, and opposite scalar,
give the following kernels up to nonzero constant factors.
$$
 \frac{u_s^4}{R_x^6},\qquad
 \frac{u_s^2}{R_x^5}\binom{u_i}{v_i},\qquad
 \frac{1}{R_x^3}.                                            \tag{3}
$$
For the last, the two fermionic contractions give the determinant. Cross-tests
between different types have no full pairing. The two rows of the current
test are separate choices of the spectator spin.

For a homogeneous polynomial $P$ of degree $d$,
$P(D)R_x^{-p}=(-2)^d(p)_d P(u)R_x^{-p-d}$, with rising factorial $(p)_d$.
This proves independence for both scalar rows of (3), including the
$D$-constant numerator of the curvature square. For the current, vanishing
against its first test row implies $P_1(u)u_1+P_2(u)u_2=0$. At degree zero
this forces zero. Otherwise $(P_1,P_2)=(-u_2,u_1)H$ with $H$ homogeneous
of degree $d-1$. The second test row gives, after discarding $u_s^2$,
$$
 (-2)^{d-1}(5)_{d-1} R_x^{-4-d}
 \big[-2(d+4)H+2(d+1)H\big].
$$
Indeed $P\cdot v=R_x H$, and differentiating one $v$ contributes
$2(\partial_1P_2-\partial_2P_1)=2(d+1)H$. The remaining coefficient is
$-6$, so $H=0$. Multiple derivative degrees of the same type separate by
homogeneity. This proves injectivity of the free one-site tests.

**Passage to physical words.** Suppose a nonzero finite linear combination
of ordered derivative assignments at $k$ distinct labeled positions vanished
with all separated spectators. Choose the same order of positions in every
term. For each term multiply its coefficient by its product of moving
amplitudes (2) and the engineering factors, then divide the entire relation
by the largest modulus of those coefficients. Take a subsequence on which
the normalized vector converges. Some coefficient still has modulus one.
Divide out each chosen spectator amplitude as well. The leading comparison
now gives a free null relation for all the separated smooth probes. The
error tends to zero because each normalized coefficient is bounded and
the list is finite. This argument needs no lower bound on an individual
moving amplitude beyond its nonzero relative reading.

To see the contradiction for $k>1$, take one reflected detector near each
of $k$ fixed distinct centers in the rescaled ball. The free separated Wick
kernels are smooth, so the smeared identities give pointwise identities
there. Only **after** taking the free limit, let detector displacements be
$\delta x_j$ and send $\delta$ down to zero. Take the maximal sum $W$ of
engineering weights including derivatives among nonzero limiting terms.
Multiply by $\delta^{W+\sum_j w'_j}$ with $w'_j$ the detector weights.
A Wick contraction joining different centers is bounded with all fixed
derivatives there. It loses a strictly positive power compared to pairing
all letters within the local pairs, since each crossed line has positive
weight. The same holds if derivatives hit such a line. Lower total weights
vanish as well. Thus only full local pairings at maximal weight survive.
For each matching type assignment the graded reordering sign is common
to all derivative allocations. We obtain tensor products of (3) and their
derivatives in independent variables. The tensor product of the finite
injective test maps is injective, a contradiction. There is no interchange
of a cutoff limit with a moving collision. At one site the same proof uses
just (3).

Hence the labeled separated insertions have precisely the free linear
tensor spaces asserted here. Joint smearing that identifies or symmetrizes
slots is a separate operation.

## 3. Both weak coefficients in a single scheme

Use the compatible frame of the LLC benchmark §§2–4, expression (N1).
The undotted lower-minus charge changes sign under
$L=\operatorname{diag}(1,-1)$, and the dotted change $i\sigma_1$ has
determinant one. Transform all dotted derivatives and fields together. Set
$F^{\rm raw}=\rho_F f^{\rm LLC}$ and
$X^{\rm raw}=\rho_X\bar\lambda^{\rm LLC}$ in this free reading. The
BV-completed dictionary has $f_{++}-2i\lambda^{\ddagger-}_{\rm old}=4b$
and $2\bar\lambda_{\dot i}=D_ic$. We compare the physical slice of these
readings with the formal letters, retaining the first-jet KT normalization
of the pinned gauge/KT note §4. We do not assume an all-orders BV change
of variables on the physical density.

Let $T$ be the linear comparison of the free modules with common derivatives,
$T(O_p)=A O$, $T(J_{p,i})=B J_i$, $T(G_p)=C G$.
The comparison of the charge itself is by $Q$. From (2) and the benchmark,
$$
 A=16o\rho_F^2,\quad B=\sqrt a\,z\rho_F\rho_X,\quad
 C=m\rho_X^2/4,\qquad Q=-\sqrt a\,z\rho_X/\rho_F .
 \tag{4}
$$
For example $F X$ maps to $2\rho_F\rho_X bD_i c$. The ordered dotted
bilinear uses the determinant of the dotted frame. The letter scales
are nonzero, with $\rho_F=2$ in the positive canonical gauge coordinate.
We keep them symbolic to see both cancellations.

In BK units $d_1 O=2(D_2J_1-D_1J_2)$ and $d_1J_i=D_iG$.
Thus $Q^{-1}TqT^{-1}$ acts by its first arrow times $t_O$ and its
second arrow times $t_J$, **exactly** at each scale of the chosen dictionary,
where
$$
 t_O=\frac{\kappa B}{2QA}=-\frac{\kappa}{32o},\qquad
 t_J=\frac{\tau C}{QB}=\frac{r_A m z^{-2}}6 .
 \tag{5}
$$
The old relative theorem transported by the signed four-root comparison
already gives $t_O/t_J=1+o(1)$. Its independent scalar calibration
$-r_A m z^{-2}=3g^2/(16\pi^2)[1+o(1)]$ and curvature consequence
$\kappa/o=g^2/\pi^2[1+o(1)]$ give
$$
 t_O=t[1+o(1)],\qquad t_J=t[1+o(1)],\qquad
 t=-g^2/(32\pi^2).
 \tag{6}
$$
Use $g^2=4/\beta$ of the signed comparison with its canonical weak
coordinate $V=A_{\rm raw}/2$. In particular (6) checks the **gradient**
with the same parameters as the curl. It is not obtained by fitting $C$
to the second equation. The symbol $t$ includes the coefficient of the
physical one-loop action. For the convention in [the fan calculation](fans.md)
it is $-g$ times the first power of $g/(32\pi^2)$, with loop counter removed.

For a quantitative description use the coefficient $\ell^1$ norm on the
ordered derivative basis, including tensor products with independent
translation variables at each point. In this norm each shift has norm one.
Writing a superscript $(k)$ for the graded sum over $k$ labeled slots gives
$$
 \left\|Q^{-1}T^{\otimes k} q^{(k)} (T^{\otimes k})^{-1}
      - t d_1^{(k)}\right\|
 \ \le\ k\max\{4|t_O-t|,\ |t_J-t|\}=o_k(g^2).                 \tag{7}
$$
Each column has at most two curl terms or one gradient term per slot.
Local shells enclosing disjoint supports give precisely the signed sum.
There is no factor growing with the symbolic derivative orders in (7).
This is a coefficient estimate, with no bound claimed for the norms of
arbitrarily differentiated test functions.

## 4. What the exact physical calculation decides

Already (1) and freeness show that within this physical subcomplex the
cohomology is the line of $G_p$ with no derivatives. Indeed rescale the
two nonzero arrows in the Koszul calculation of [the quadratic note](quadratic.md).
In particular the closed current curl and both derivatives of $G_p$ are
exact. For fixed labeled separated slots, tensoring over the field leaves
only their corresponding scalar tensor class. This conclusion concerns
the indicated subcomplex. A preimage from another physical sector could
change cohomology in the larger algebra.

There is no claim of an exact value for $t_O-t_J$ beyond (5), of a physical
quantum product at coincident roots, of equality of all nonlinear BV source
maps, or of nonperturbative agreement at higher orders. The estimates used
here leave those E12.2 questions open.
