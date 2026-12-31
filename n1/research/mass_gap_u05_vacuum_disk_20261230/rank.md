# Nullity, parity and the massless one-point function

Use the [physical polynomial](contacts.md) with an even, nonempty
box. A link field is called active when $g_\beta(U)\ne0$.
The exponential plaquette factor is strictly positive for every
real $\beta$, so the [set of active fields](Collar.lean) depends
only on the collar.

## Coefficients on a single field

Let $\lambda_i\in[0,1]$ be the eigenvalues of $D^\dagger D$ with
multiplicity. The [real fourth-power formula](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43d77c8743a1804e301d71508d446c9e277b797c/n1/research/mass_gap_u05_boundary_words_20261230/Fourth.lean)
continues to a [complex polynomial identity](FactorLine.lean) on
each active field,

$$
 P_U(z)^4=g_\beta(U)^4
          \prod_{i=1}^{2p}\big(\lambda_i+(1-\lambda_i)z^2\big).
$$

Every zero lies on the imaginary axis. The fourth power is invariant
under $z\mapsto-z$ by [direct evaluation](Quadratics.lean).
A zero at the origin contributes an $X$ factor. At a nonzero
root $z_0$ the opposite root is distinct and
[division by the pair](Extract.lean) gives
$X^2+(-z_0^2)$, with positive real constant. These factors
have positive value at one. [Induction](Imaginary.lean) on degree
with the original orientation at one proves that every coefficient
of $P_U$ is real and nonnegative. For a field outside the active
set the [whole polynomial vanishes](Oriented.lean).
[Link integration](PositiveWeights.lean) preserves coefficient
positivity. We use no assertion that the roots of the average
are confined to the imaginary axis.

Let $K$ be the [number of zero eigenvalues](NullModes.lean).
By [unitary diagonalization and the Gram rank](NullRank.lean),
$K+\operatorname{rank}_{\mathbb C} D=2p$. The lowest nonzero
power of the fourth power is $2K$, since a zero mode contributes
$X^2$. [Additivity of the lowest degree](Lowest.lean) makes
$K/2$ the first nonzero order of $P_U$.

For a second restriction, reflection of the variable preserves
$P_U^4$. If it changed the sign of $P_U^2$, comparison of the
first nonzero coefficient of this square, of even degree, would
give a contradiction. Hence $P_U(-z)=\pm P_U(z)$. Comparing with
the leading term at the origin proves the
[selection rule](ZeroOrder.lean)

$$
 [z^j]P_U\ne0\quad\Longrightarrow\quad
 g_\beta(U)\ne0,\qquad 2j=K+4\ell,\quad \ell\ge0 .
$$

At the first allowed order the converse holds. No divisibility
of the overlap index by four is assumed.

## A point test in the full ensemble

At order one the integrand is strictly positive exactly on
active fields of nullity two by [the support calculation](MasslessTest.lean).
This criterion uses the full weighted, globally ordered reading.
It is continuous on the full link space by
[the compact-word theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/054078e2c41532315882e23cc7970c1adfa3d2df/n1/research/lattice_gap_dag_20261229/LatticeDag/Compact.lean).
Every nonempty open set has positive product Haar measure.
Consequently the integrated coefficient vanishes precisely
when that integrand vanishes **everywhere**.
[FullSupport](FullSupport.lean) applies the same argument to
every order, including all vanishing gauge weights.
The positive denominator follows from the original flat AP operator.

Write $P_+(a,\beta,m)$ for the real part of the one-site
`plusRaw` reading with the [original convention](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43d77c8743a1804e301d71508d446c9e277b797c/n1/research/mass_gap_u05_boundary_words_20261230/AllPairs.lean).
At zero mass [the sum of the two chiralities](FirstPair.lean) gives

$$
 \frac{Z'(0)}{Z(0)}
   =\langle\mathcal O(Q)\rangle_0
   = 2 n^4 a^3 P_+(a,\beta,0).
$$

Thus [the one-point theorem](OnePoint.lean) proves
$P_+(a,\beta,0)\ge0$ for $a>0$, with strict positivity equivalent
to existence of an active rank-deficiency-two configuration.
The answer at a given $n$ is independent of $\beta$ and $a$.
A field with eight zero modes, for example, first contributes
at order four. It gives no direct evidence for order one.

This is a test for the finite, bare, massless expectation.
It supplies neither the existence of a rank-deficiency-two
field nor a nonzero renormalized separated scalar in a selected
continuum sector.
