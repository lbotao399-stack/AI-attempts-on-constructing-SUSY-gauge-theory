# The separated chiral square on the whole vacuum space

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Li Botao, operator. OpenAI Codex GPT-6, 1 January 2027.
Input [c0acad9c](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/c0acad9ce14bbab6b79b84128e6fcccfd19fa138).
This argument supplies the square used after [Descent (5)](../mass_gap_20261227/gap_separated_descent_dec27.md)
and in [Ward §1](overlap_ward_rapid_jan01.md). It uses smooth separated profiles
and one fixed reflection plane. No energy threshold or rate of approach to the
vacuum projector is needed.

## 1. Hypotheses and notation

Use the [corrected source prescription](overlap_joint_construction_jan01.md)
and [support change](overlap_anchor_flags_jan01.md) for the fitted massless adjoint
Majorana half-overlap of SU(2), fixed collar, orientation, periodic links, zero
angle, trivial imposed center and antiperiodic spin on all four axes (A).
Keep all saturations, including at zero density, and the one original signed
vacuum division. Take the cutoff limit first at fixed selected period, then
the selected period limit. Keep the same almost-every-coupling qualification
and $e=0$ selection of [Symmetry](overlap_schedule_symmetry_dec26.md)
and [Vacuum](vacuum_pressure_common_zeros.md). This is a condition on the
energy density. P is the auxiliary fixed magnetic period with periodic spin,
the same bare data as A at each cutoff and only A subtractions.

Use the original local, high-source, normalized reflection and November hypotheses
on this same family, in particular the inputs of the
[high expansion](../actual_corrected_common_gap_original_antecedents_20261231/original-high-Expansion-and-spatial-EnergyNorm.md)
and [magnetic comparison](../actual_corrected_common_gap_original_antecedents_20261231/magnetic-Pair-Band-Functional-Nonvanishing.md).
The argument assumes the separated Symmetry algebra, [Sectors §§1,5](overlap_schedule_sectors_dec26.md),
[Ring, Theorem 1(b)](overlap_chiral_ring_relation_dec27.md),
[Expansion (16)](overlap_schedule_expansion_dec27.md) and
[Functional (7)–(9)](../mass_gap_20261227/gap_periodic_functional_dec27.md) with their
actual input estimates, including Pair and Band. It does not reprove these inputs.

Write $\omega,\omega_P$ for the two functionals, $\Omega$ for the A vacuum,
$\mathsf E=1_{\{0\}}(H)$ for the projection onto all zero-energy vectors,
$\mathcal M$ for the abelian algebra of Sectors, Theorem 2(a), and $z_V$
for the vacuum compression of the A-centered local field of $V$ at unit
integral. Use $\varphi=\mathsf M_+$, the dimension-three chiral bilinear,
$q=\bar{\mathsf Q}_-$ and the finite-dimensional quotients $\mathcal Q_w$
of Ring. Denote the separated two-point constants by $\xi,\xi_P$ and the
sector value $z_\varphi(\lambda)$ by $v$. The translation-invariant projection
of Sectors is precisely $\mathsf E$ because the joint spectrum satisfies
$p^0\ge|\mathbf p|$. Thus $p^0=0$ forces $\mathbf p=0$, even with continuous
spectrum arbitrarily close to zero. We prove
$$
 z_\varphi^2=\xi\,1_{\mathsf E\mathcal H},\qquad \xi=\xi_P>0 .
$$
The square here is a product of two compressions. Simply projecting a pointwise
product would not in general give this result.

## 2. The separated constants before descent

Use [Nonvanishing §1](../mass_gap_20261227/gap_nonvanishing_dec27.md)
only through its periodic signed product rule. It uses the shell estimate
$3+(w+1/2)+1-(7/2+w)-1/10=9/10$, the transferred null relations of
Functional (7) and the empty-spectator identity at $e=0$. In its (2)
the numbers are A-centered even on P. The same argument applies to both
dotted components. This gives the constancy step without the one-form
primitive of Descent. For either functional $\nu$ and disjoint smooth tests,
Symmetry (5) gives, with its coefficient $a>0$ and matrices $t^\mu$,
$$
\begin{aligned}
 0={}&\nu((\bar{\mathsf Q}_{\dot\alpha}\mathsf Q_\alpha\varphi)(f_1)
                         \varphi(f_2))
   -\nu((\mathsf Q_\alpha\varphi)(f_1)
                         (\bar{\mathsf Q}_{\dot\alpha}\varphi)(f_2))\\
   ={}&-a\sum_\mu t^\mu_{\alpha\dot\alpha}
                       \nu(\varphi(\partial_\mu f_1)\varphi(f_2)).
\end{aligned}
$$
The minus on the first line comes from the odd first factor. Both
$\bar{\mathsf Q}_{\dot\alpha}\varphi$ vanish. The four $t^\mu$ are linearly
independent. Exchange the even insertions to get the other four derivatives.
The complement of the diagonal is connected in each case. Thus the answers
are $\xi\int f_1\int f_2$ and $\xi_P\int f_1\int f_2$. Functional (8) with
the positive tests of Pair gives, in the unit box coordinates of Nonvanishing (7),
$$
 \xi_P\ge \frac{c_{x,f,g}}{C_x d^8\int_{[0,1]^4} f\,\int_{[0,1]^4}g}>0.
$$
This alone says nothing about the sign of the A coefficient.

## 3. A vector estimate with the very same coefficient

Use the smooth unit-integral pair $A_r(0)$ and radial unit test $\psi^{r,0}$
of Functional (9) at $r=a_l$ for large interior $l$, not a point product.
Take the center $0\in\Lambda_l$ and the link plane $x_4=-a_0/2$ of
[Generation §2](overlap_schedule_generation_dec26.md). For all sufficiently
large $l$ the profiles have margin $a_0/4$ there. Identify the translated
half-space with the original one after taking limits. For each of the
finitely many shapes below make the auxiliary choices jointly.

Take the A coefficient $D_r\in\mathcal Q_6$ of Functional (9) **before**
pairing (16) of Expansion with $\Omega$. To see that its estimate holds
for vectors, expand the two centered factors into the full product, two
singletons times the negative means, and the product of means. Use (16)
with $W=1$ for each nonempty subset, all at order six. The coefficients
of the subsets in thin units cost at most $C\Xi_l^C$ by Short (11).
Apply the contraction $1-|\Omega\rangle\langle\Omega|$ to the sum of the
remainder vectors. This kills every auxiliary number, subtracts the mean
of the product and centers the local field. A null representative has zero
vector, by pairing with its reflection across this fixed margin. Thus the
vector coefficient is precisely the class used in the two scalar tests,
including the same linear combination of subset tunings. The conversion
in Functional §5 costs $C\Xi_l^C r^{-6-1/100}$ for the pair. With
$M_{0,l}=a_0/r$, $\epsilon=1/100$ and $\theta=7-\epsilon$ this gives
$$
\begin{aligned}
 \|[A_r(0)]-\xi\Omega-[\overline O(D_r;\psi^{r,0})]\|
 &\le C\Xi_l^C r^{-6-1/100} M_{0,l}^{-7+3/200}\\
 &\le C r^{-6-1/100+7-3/200-1/100}
 = C r^{193/200}\le C r^{9/10}.
\end{aligned}
$$
Here the combined $\Xi_l^C$ is bounded by $M_{0,l}^{1/100}$ eventually.
This step needs the vector estimate. Convergence against each fixed
spectator alone does not imply convergence in Hilbert norm.

By Sectors §5(b), integrating its constant $S^z$ on these two profiles gives
$$
 \langle z^*\Omega,[A_r(0)]\rangle
 =\langle\Omega,z z_\varphi^2\Omega\rangle\qquad(z\in\mathcal M).
$$
Cyclicity on $\mathsf E\mathcal H$ gives $\mathsf E[A_r(0)]=z_\varphi^2\Omega$.
The corresponding single-field identity follows from Sectors (1a) and §5(a).
Project the vector estimate and use the P estimate with $W=1$,
$$
 \|(z_\varphi^2-\xi-z_{D_r})\Omega\|\le C r^{9/10},
 \qquad |\xi_P-\xi-m_P(D_r)|\le C r^{9/10},
$$
where $m_P$ is the P mean of the A-centered field of unit integral.

## 4. One finite-dimensional elimination for both errors

Use the neutral scalar projection of [Nonvanishing §3](../mass_gap_20261227/gap_nonvanishing_dec27.md).
For clarity, a rotation changes the shape. Functional (9) gives a coefficient for
that shape. Covariance in A gives a second coefficient for it, the rotation of $D_r$,
since $\psi$ is radial. A charge transformation gives a second coefficient
for the same shape because the pair has total charge zero modulo four.
Compare both in A by smearing the translated estimates with finitely many
$g_j$ and testing beside $W_j$ separating $\mathcal Q_6$. A full-rank
minor at $g_j$ stays invertible with bounded inverse at $g_j*\psi^{r,0}$.
The two coefficients therefore differ by at most $C r^{9/10}$ in that quotient.
Both $V\mapsto z_V$ and $m_P$ are bounded there by Sectors §5(a) and
Functional (7). Hence **after compression** both error estimates survive
the replacement. No rotation or charge invariance of P or of an individual
vacuum is required.

The Haar projector on this finite-dimensional representation belongs to the
convex hull of the compact set of representation matrices. Fix a finite
convex decomposition, independent of $r$. For its actual rotated shapes
repeat §3 with the same plane. Both inequalities hold with the projected
coefficient $D_r^{\rm av}$. For each such shape use the A expansion with
the signed word $qW$. The pair and the identity are closed, so
$\omega(A_r qW)=\omega(qW)=0$. The separated Ward rule for the even
coefficient moves $q$ from $W$ to that coefficient with a minus.
The same detecting argument at $\mathcal Q_{13/2}$ gives
$|qD_r^{\rm av}|\le C r^{9/10}$. This argument uses closure for each
transformed pair, without commuting the fixed component $q$ through Haar averaging.

On the neutral scalar subspace restrict $q$ to a fixed complement of its
kernel. The inverse on its image is bounded in finite dimension. Ring,
Theorem 1(b) puts the kernel in $q\mathcal Q_{11/2}$. Consequently
$$
 |D_r^{\rm av}-qY_r|\le C |qD_r^{\rm av}|\le C r^{9/10},
 \qquad m_P(qY_r)=0,\qquad z_{qY_r}=0 .
$$
The last two identities hold at each $r$ by the periodic product rule and
Sectors §5(a). There is no limit of $Y_r$ to assume. Therefore
$$
 |\xi_P-\xi|+\|(z_\varphi^2-\xi)\Omega\|
 \le C(1+\|m_P\|+\|V\mapsto z_V\|)r^{9/10}\longrightarrow0 .
$$
The cyclic vector of an abelian algebra is separating, since an operator
killing it kills the dense orbit. This proves the asserted operator identity.
In the sector representation $v=\pm\sqrt{\xi}$ almost everywhere. Centering in A
gives $\int v\,d\mu=0$, so each sign has measure $1/2$. This gives no count
of the pure vacua within either sign. The division in the shifted descent
has $|1/(2v)|=1/(2\sqrt{\xi})$.

Only the square and this division have been supplied here. The spatial
energy estimate and the spin and radial primitives in Descent, the local
curl estimate and the Ward construction have their own hypotheses. No
conclusion about the spectrum on $(1-\mathsf E)\mathcal H$ follows here.
