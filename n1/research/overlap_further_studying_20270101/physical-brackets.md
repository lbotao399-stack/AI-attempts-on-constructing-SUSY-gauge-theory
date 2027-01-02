> **Archived draft, 2 January 2027.** Physical conclusions and self-assessments are withdrawn pending verification. See the [scope audit](AUDIT.md) before using this note.

# The local supersymmetry brackets on every physical field cut

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Use the four-AP massless limits of
[Zero selection](zero-selection.md). For the local maps of
[Local flux](flux-collapse.md), including the unit, we prove
\[
 \begin{split}
  \{q_\alpha,q_\beta\}&=0,\qquad
                  \{\bar q_{\dot\alpha},\bar q_{\dot\beta}\}=0,\\
  \{q_\alpha,\bar q_{\dot\beta}\}
               &=a\,t^\nu_{\alpha\dot\beta}\partial_\nu,
  \qquad a=\lim_i a_i>0 .                                          \tag{1}
 \end{split}
\]
Here $\partial_\nu V(g)=-V(\partial_\nu g)$ and
$t^\nu_{\alpha\dot\beta}=(\gamma_\nu C^{-1})_{\alpha\dot\beta}$,
in the conventions of [Mixed normalization](mixed-normalization.md).
Thus the common rescaling $a^{-1/2}$ fixes the derivative
coefficient to one. This is a statement about **all separated
local fields**, before identifying a Hilbert domain or determining
the additional filtration by anomalous charge.

For the first line we adapt [Local algebra §3](../overlap_adjoint_20261205/overlap_supercharge_algebra_dec25.md)
and give the finite-group exclusion explicitly. For the second
line we use a shorter argument. The only exact tests of the
mixed bracket required in advance are on the two masses. A
normalized residual obeys a free Ward identity by
[Plane tests §5](plane-tests.md). In this identity a mass
pair supplies the neutral vector and Jacobi supplies both
supercurrents. This avoids a hypothesis on the size or even
nonvanishing of a trace anomaly.

## 1. Coordinates and normalization

Write $H$ for the spin cover of the orientation-preserving
signed permutations. We use only this finite action on the
physical fields, allowing even the lower neutral vector as
a possible output. Choose the equivariant sections of
[Thin frame](thin-frame.md), retaining the spin lift $P$ of
coordinate inversion which acts by $\gamma_5$ on spinors.
The ordered lifts and window change commute with $H$ and the
antilinear reflections, as in [Symmetry §8](../overlap_adjoint_20261205/overlap_schedule_symmetry_dec26.md).
Indeed the readings are on the full lists and use the orbit
average, transport of the site and profile derivatives, and
the reflected field order. In particular the mixed bracket
and a derivative both change sign under $P$. The two indices
of $q$ transform as a plus spinor, those of $\bar q$ as
a minus spinor. The sign of the vector index of the current
is canceled by that of the derivative of the shell cutoff.

Let $U$ be the two-dimensional charged mass space, with
charge two modulo four. The neutral vector and $U$
exhaust the six bilinears of weight three. The $P$-odd
even fields of weight exactly four in free coordinates
are
\[
               2V\oplus U_+\oplus U_- ,
 \quad V=(1/2,1/2),\quad U_+=(3/2,1/2),\quad U_-=(1/2,3/2).         \tag{2}
\]
The pairs denote restrictions of the two-spin representations
to $H$. In fact the two letters must be of the same chirality,
one with a single derivative. After the Weyl equation
$\partial X_+$ has type $(1,1/2)$, so its tensor with $X_+$
gives $V+U_+$. The other sign gives $V+U_-$. The two vector
copies are gradients of the scalar bilinears. No degree-three
fermion monomial has the required parity or weight. Throughout
the finite-dimensional argument free coordinates on each cut
are the invertible maps $I_j$ of Thin frame with the unit
convention of Plane tests.
For clarity, write $v$ for the vector character,
$f$ for that of two-forms, $A,B$ for one plus each
of the self-dual and anti-self-dual characters. The spinor
characters $p,m$ satisfy $p^2=A$, $m^2=B$, $pm=v$.
Thus $f=A+B-2$, $U_+$ and $U_-$ have characters
$v(A-2),v(B-2)$. The averages of $v^2,v^2(A-2),v^2(B-2)$
are $1,0,0$. The averages of $vf,Af,Bf,v^2f$ are
$0,1,1,2$. All averages can be taken over the 192
proper signed permutations since these products descend.
The enumeration is given below.

Consequently any vector response to a scalar through
weight four is in the span of the two mass derivatives
and the lower neutral vector. Indeed the gradients and
the lower vector are independent. Test in the $I_j$
coordinates and multiply a derivative by $a_j$.
In the limit the three vector copies are independent
in separated pairings. For the gradients differentiate
the nondegenerate cross kernel proportional to $|y|^{-6}$,
and for the neutral vector use its nonzero reflected
pairing. The cross pairings with the neutral vector are
zero in these free tests. Equivalently the vector
Gram matrix tested with derivatives of the mass profiles
and with the neutral profiles has full column rank for
large fixed $j$. The same works for the whole two-spin
matrix via the invertible $t^\nu$ identification.

Write $D_{\alpha\dot\beta}=\{q_\alpha,\bar q_{\dot\beta}\}$.
[Mixed normalization (4)–(5)](mixed-normalization.md) and
[Zero selection §3](zero-selection.md) give its action on
$U$ in tests with these **low** spectators. In detail the
fixed-box identity holds with a mass or neutral vector as
exterior, and with derivatives by differentiating profiles.
Use the bounded invertible comparison of
[Volume currents §§4–5](volume-currents.md) for these
minimal cuts on the same subsequence. At fixed separated
profiles the nested measurement equals that of the local
matrix product by Local flux §5. Since these tests
separate all three possible vector copies, we have
\[
                   D_{\alpha\dot\beta}|_U
             =a\,t^\nu_{\alpha\dot\beta}\partial_\nu|_U             \tag{3}
\]
as fields, hence also against all higher spectators.
This argument does not transport a nonminimal weight-four
matrix between the two prescriptions.

For each fixed cut write
\[
   \nabla_{\nu,j}=a_j I_j^{-1}\partial_\nu I_j,\qquad
   Q_{\alpha,j}=\sqrt{a_j}\, I_j^{-1}q_\alpha I_j,\qquad
   J_j=a_j^{-1/2} I_j^{-1}J
\]
and likewise on the other chirality, always with the
appropriate output cut. Testing $\nabla_{\nu,j}$ by a
finite separating set of free measurements shows convergence
to the free derivative. Indeed the image readings converge
by the profile rule and the testing matrices have bounded
left inverses by Thin frame (2) and
[Rotation detectors §§1–3](rotation-detectors.md).
This argument applies to finite matrices including lower
weights and units.

Normalize the nonzero current vector $J_j$ by its norm.
Each limit point is conserved, by Full divergence on
separated scaled profiles and the same separation. In the
weight $7/2$ space a vector with a plus spin index has
two couplings by $P$ and the average of $v^2 f$ above.
They are the two tensors in [Separated currents §2](separated-currents.md).
Their conserved subspace in free coordinates is precisely
the line $S_\mu=\gamma(F)\gamma_\mu X$ by the nonzero
divergence test in Mixed normalization §3. Thus
$J_j=c_j S+o(|c_j|)$ with $c_j\ne0$ eventually, and
the reflected formula uses $\overline c_j$.
The derivative of the shell cutoff in Local flux (2)
costs $a_j^{-1}$. Testing the resulting separated product
on the same finite detecting systems gives on each cut
\[
                 Q_{\alpha,j}=c_j q^0_\alpha+o(|c_j|),
       \qquad \bar Q_{\dot\beta,j}
             =\overline c_j\bar q^0_{\dot\beta}+o(|c_j|).            \tag{4}
\]
Here $q^0,\bar q^0$ are just the supplied free fluxes of
[Physical charges Lemma 1](../overlap_adjoint_20261205/overlap_physical_charges_dec25.md).
Use their anticommutator $c_0 t^\nu\partial_\nu^0$,
$c_0>0$, on (3). Since the derivative is nonzero,
$|c_j|^2\to a/c_0$. This fixes the leading magnitude
without a prior mixed bracket outside $U$.

## 2. The equal-chirality bracket

By the average of $Af$ and $P$, a plus spinor occurs
once in the odd field space through $7/2$, and similarly
for a minus spinor. The maps $U\to(q_\alpha U)_\alpha$
and $U\to(\bar q_{\dot\alpha}U)_{\dot\alpha}$ thus each
have rank at most one. Their kernels intersect trivially
by (3), hence both have rank one. Write
$\bar\varphi\ne0$ for a mass killed by $q$ and $\varphi\ne0$
for one killed by $\bar q$. By (4) the normalized free
coordinate of $\bar\varphi$ tends projectively to
$B_-=X_{\dot1}\cdot X_{\dot2}$, since this is the kernel
of $q^0$ among the mass bilinears. The opposite kernel
is $B_+=X_1\cdot X_2$.

Form the symmetric tensor
\[
            C_{\mu;\alpha\beta}
               =\tfrac12(q_\alpha J_{\mu\beta}
                                    +q_\beta J_{\mu\alpha}).
\]
It is conserved because the local maps commute with
derivatives, and its flux gives $\{q_\alpha,q_\beta\}$
by Local flux (9). In particular its flux on
$\bar\varphi$ is zero. A tensor
\[
       L_{\mu\nu;\alpha\beta}\partial_\nu B,\qquad B\in U,
       \quad L_{\mu\nu;\alpha\beta}
                 =([\gamma_\mu,\gamma_\nu]C^{-1})_{\alpha\beta}    \tag{5}
\]
is conserved with zero flux by antisymmetry. Here $C^{-1}$
in spin matrices denotes inverse charge conjugation.
We show that these two improvements exhaust $C$.

Suppose otherwise. In the $I_j$ coordinates project the
tensor off the span of (5), and divide the remainder by
its own norm in a fixed invariant inner product. This is
still a conserved physical tensor with zero flux on
$\bar\varphi$, because the removed terms were exact
physical improvements for that $j$. Its limiting tensor
along a subsequence is a unit vector perpendicular to the
free improvements. Indeed their span converges by the
derivative comparison in §1. Testing conservation and the
zero flux on the normalized $\bar\varphi$ by scaled shells
gives conservation and zero flux on $B_-$ in the free
theory. In this last test each derivative of a profile
has the same mesh factor, which can be canceled. One
may insert arbitrary further separated probes.

We detail the finite tensor check excluding that unit
vector. Write $l=A-1$, $r=B-1$ for the spin-one
characters. In the $P$-odd space (2) plus the vector
of weight three the multiplicities of couplings are
controlled by
\[
 \begin{array}{c|c}
  \text{character}&\text{average}\\ \hline
      l v^2 &1\\
      l v^2(A-2),\quad l v^2(B-2)&1,\ 1\\
      l^2(B^2-3B+1)&1 .
 \end{array}                                                       \tag{6}
\]
For all averages in §§1–2 one can enumerate a permutation
$\pi$ of the four axes and all $s_i=\pm1$ with
$\prod s_i=\operatorname{sgn}\pi$. Sum $s_i$ on fixed
axes to obtain $v$. For each $i<j$ add
$s_i s_j$ times the oriented coefficient of
$e_i\wedge e_j$ in $e_{\pi i}\wedge e_{\pi j}$ to $f$,
and use instead its coefficient after the Hodge star to
obtain $f_*$. Then $A,B=1+(f\pm f_*)/2$ respectively.
These are rational sums. See the [enumeration](test_np_physical_brackets.py).

Thus the vector copies allow just (5) on the two
gradients and the corresponding tensor $L_{\mu\nu} R_\nu$
on $R_{\beta\dot\gamma}=X_\beta\cdot X_{\dot\gamma}$.
The latter is not conserved. Its divergence includes
$X_{(\alpha}\cdot\partial_{\beta)\dot\gamma}X^{\dot\gamma}$
which vanishes by the field equation, and
$(\partial_{(\alpha|\dot\gamma|} X_{\beta)})\cdot
X^{\dot\gamma}$ which does not. No other term contains
both chiralities. Its coefficient must vanish.
The coupling to $U_-$ is the possible extra lattice
coupling. The last line of (6) shows that its copy of
$(1,0)|_H$ inside $V\otimes U_-$ already occurs in
the restriction of the highest spin $(1,2)$. Therefore
its image lies in this summand. The divergence in free
coordinates on this summand is injective. It intertwines
the full free rotation group and is nonzero on the
highest component, which differentiates
$X_{\dot1}\cdot\partial_{1\dot1}X_{\dot1}$
by $\partial_{1\dot1}$. The term
$X_{\dot1}\cdot\partial_{1\dot1}^2X_{\dot1}$
has nonzero independent jets and the term with two
equal odd jets vanishes. This excludes the entire
coupling. No continuous rotations of the interacting
theory are assumed here.

For $U_+$ the only remaining coupling modulo the two
gradients is represented by the free current
\[
       K_{\gamma\dot\gamma;\alpha\beta}
            =X_\gamma\cdot\partial_{(\alpha|\dot\gamma|}X_{\beta)}.
\]
Indeed its totally symmetric projection on the three
undotted indices is nonzero. Its conservation follows
from the Weyl and wave equations. For clarity the
nonzero free flux used in [Local algebra Theorem 1](../overlap_adjoint_20261205/overlap_supercharge_algebra_dec25.md)
can be seen without a choice of the overall kinetic
normalization. Let $G_{\gamma\dot d}$ be the propagator
from $X_\gamma$ to $X_{\dot d}$, suppressing the color
metric. In compatible spinor units
$\partial^{\gamma\dot c}G_{\gamma\dot d}
 =c\delta^{\dot c}_{\dot d}\delta_0$ with $c\ne0$.
Consequently
$\partial^{\gamma\dot c}\partial_{\alpha\dot c}
G_{\beta\dot d}=c\delta^\gamma_\alpha
\partial_{\beta\dot d}\delta_0$ by the two-spinor
Laplacian identity. In the divergence of a single
contraction with $X_{\dot d}$ the first letter gives
$-c\partial_{\alpha\dot d} X_\beta$ after testing by
a cutoff equal to one. The second gives
$-c\partial_{\beta\dot d} X_\alpha$ by differentiating
the remaining letter against the delta derivative.
Symmetrize in $\alpha,\beta$. Thus on $B_-$ one
obtains a nonzero multiple of
\[
  (\partial_{(\alpha\dot1}X_{\beta)})\cdot X_{\dot2}
          -(\partial_{(\alpha\dot2}X_{\beta)})\cdot X_{\dot1}.
\]
The two terms contain independent jets. A double
contraction cannot cancel this quadratic part. Signs
here are for divergence, with a common minus for flux.
It follows that the limiting tensor lies in the free
improvement span, a contradiction.

We have proved (5) exhausts $C$, without dividing by
a prescribed power of a running coupling. Its flux
on every separated word vanishes. The same proof with
the signs of chirality interchanged gives the other
equal-chirality bracket.

## 3. Normalizing a possible mixed residual

Set $A_{\alpha\dot\beta}=D_{\alpha\dot\beta}-
a t^\nu_{\alpha\dot\beta}\partial_\nu$. This is a vector
of even derivations on separated products, commuting with
derivatives and killing the unit. Fix a cut $w\ge9/2$
and suppose the vector is nonzero there. Use a **common**
normalization
\[
       b_j=\max_{\alpha,\dot\beta}
        \|I_j^{-1}A_{\alpha\dot\beta} I_j:E_w\to E_{w+1}\|,\qquad
       T_{\alpha\dot\beta}=\lim_j b_j^{-1}
                         I_j^{-1}A_{\alpha\dot\beta} I_j             \tag{7}
\]
on a convergent subsequence, also choosing a limit of
$c_j$ in (4). The largest limiting norm is one. The
convergence on all smaller cuts uses compatible coordinates.
Every $T$ changes sign under $P$.

For any finite list $U_i$ in $E_w$, including the two
arbitrary data of the vector test, we have the **free**
identity
\[
            \sum_i\left\langle U_1\cdots(TU_i)\cdots U_n
                                             \right\rangle_0=0      \tag{8}
\]
at all distinct points. Indeed apply the hyperplane
argument of Plane tests §5 without any killed spectators.
There are only finitely many terms, all bounded in the
rescaled coordinates after division. For clarity, at a
finite $j$ the sum and all its normal derivatives on
the plane vanish by Plane tests (5) applied to each
order of the two charges, and by translation invariance.
Point convergence with derivatives gives the same zeros
for the rational limit, hence (8) everywhere off the
diagonals. We have made no assertion that the physical
kernels were analytic before this step.

By (3) every $T$ kills $B_+$ and $B_-$. We now prove
that it kills $R_{\gamma\dot\delta}=
X_\gamma\cdot X_{\dot\delta}$ as well. For any $V'\in E_w$
apply (8) to $B_+(hz),B_-(0),V'(y)$ with $y\ne0$.
Only the variation at $y$ remains. At power $h^{-3}$
the product of the first two fields gives a single
contraction times $R$. A double contraction has exactly
power $-6$, and uncontracted terms are regular. The
coefficient matrix of the four components of $R$ is
the Weyl propagator at $z$ with an invertible alternating
form on each side. As $z$ varies over the real unit
sphere these matrices span all two by two complex
matrices, since the four $t^\nu$ are independent.
Thus $\langle R(0)(TV')(y)\rangle_0=0$ componentwise.
Subtract from (8) with $R,V'$ to obtain
$\langle (TR)(0)V'(y)\rangle_0=0$.

Here $TR$ belongs to the cut through four and can be
tested by its own reflected components in $E_w$. For
these low weights this two-point separation follows
directly from free positivity. Apart from a constant
all such jets are bilinear. The reflected form at
positive time integrates the squared color-contracted
two-particle amplitude against the positive massless
one-particle measures and a strictly positive exponential.
On each letter the plane-wave polarizations, over momenta,
span the dual jet space at fixed order by irreducibility of
the on-shell spin and a nonzero polarization. Varying the
positive energy separates the finitely many derivative
orders by homogeneity. Tensor the two independent choices
of momenta and project to the required graded symmetry
and invariant color. Thus a zero form forces every
component to vanish, including total derivatives.
The unit is tested by the empty word. This proves $TR=0$.

## 4. Jacobi determines the current tests

The graded Jacobi identity and §2 imply
\[
       [A_{\alpha\dot\delta},q_\beta]
              +[A_{\beta\dot\delta},q_\alpha]=0 .                   \tag{9}
\]
Here the derivative subtracted in $A$ commutes with
each local map. Conjugate by $I_j$, multiply by
$\sqrt{a_j}/b_j$ and apply to $R_{\gamma\dot\gamma}$
in free coordinates. Every intermediate input of $A$
has weight at most $7/2$ and every output to which
$Q_j$ is applied has weight at most four. Consequently
(4) and (7) pass through the products with no unbounded
matrix remaining. Since $TR=0$ and the limiting $c_j$
is nonzero, we obtain
\[
  T_{\alpha\dot\delta}(F^+_{\beta\gamma}\cdot X_{\dot\gamma})
   + T_{\beta\dot\delta}(F^+_{\alpha\gamma}\cdot X_{\dot\gamma})=0.
                                                                    \tag{10}
\]
Indeed $q^0_\beta R_{\gamma\dot\gamma}$ is a fixed
nonzero multiple of $F^+_{\beta\gamma}\cdot X_{\dot\gamma}$
by the one-letter action of Physical charges (3).
The first term as a tensor in $\alpha,\beta,\gamma$
is alternating in the first two indices by (10) and
symmetric in the last two by the curvature spin. It
is zero: the two words for the transposition $(13)$
give opposite signs. With the dotted Jacobi identity
one obtains zero on $F^-\cdot X_+$ too.

We have now obtained precisely the killed list
$\mathcal L$ of [Rotation detectors](rotation-detectors.md)
for the **limiting** matrices. This is enough. Apply (8)
to two arbitrary inputs in $E_w$ and a list from
$\mathcal L$. This is equation (5) of that note.
By its §§2–4 one can use bilocal quadratic spectators,
pick a dual letter of a specified order by the first
Laurent coefficient, and insert its replacement by
the constant coefficient at the other end. Subtracting
the identity with the first input already counted
shows that the commutator of $T$ with each letter
count has vanishing separated tests. The second input
can be the unit or any of the alternating color triples
of weight $9/2$. Thus the separation statement of
that note applies and each commutator is zero.

The counts determine $P$, including the sign of every
derivative. Hence $T$ commutes with $P$ as well as
changing sign under it. Every component is zero,
contradicting (7). This proves (1) on the chosen cut.
All lower cuts are included and the argument works
at every higher fixed weight. The identity passes to
separated products by the derivation rule. The proof
has not assigned any coefficient to a contact term or
assumed that a correction invisible in the leading
free matrix was zero.
