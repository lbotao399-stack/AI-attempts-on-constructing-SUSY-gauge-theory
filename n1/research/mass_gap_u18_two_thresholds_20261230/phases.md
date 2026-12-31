# Distinguishing two orientations of the physical field

This note concerns `SeparatedRepresentations` and `OppositePair` in
[Contract.lean](SectorGap/Contract.lean). The two signs of the calibrated
scalar occur with probability $1/2$ each. Different signs are physically
distinguishable in a stronger sense than inequality of expectations.
The following statement concerns the full compact field algebra and a
fixed identification of the microscopic labels.

## What is an intertwiner here?

Use two Hilbert spaces and field systems $T,S$ obtained in the same
disintegration. Write $r,s$ for their maps from the common labels.
They are onto, and send one common operation $\sigma$ on labels to the
two adjoint operations. Let $\mathcal D_T,\mathcal D_S$ denote the
compact vacuum polynomial spans. A bounded linear
$B:\mathcal H_T\to\mathcal H_S$ satisfies `Intertwiner.Weak` if

$$
\langle w,B F_T(rV,f)v\rangle
 =\langle F_S((sV)^*,\bar f)w,Bv\rangle
$$

for all labels $V$, compact test functions $f$ and
$v\in\mathcal D_T,\ w\in\mathcal D_S$.
The inner product is linear in the second entry. This formulation
does not require $B$ to preserve the polynomial domain, the vacuum,
translations or the grading. Conjugating the identity for
$(\sigma V,\bar f)$ gives the reversed weak identity for $B^*$.

## Positive energy forces vacuum transport

Fix compact words $A,C$ on the two spaces. Pull each letter of $A$
across the pairing in turn. Use surjectivity of $r$ and covariance of
the two field systems to carry this out with the entire product
translated by the same $x$. Translates of compact polynomial vectors
are again in the polynomial domain. The result in
[Intertwiner.lean](SectorGap/Intertwiner.lean) is one vector $d$
independent of $x$ with

$$
\langle U_S(x)C\Omega_S,B U_T(x)A\Omega_T\rangle
  = \langle U_S(x)d,B\Omega_T\rangle .
$$

Put $C=1$. This represents the same coefficient as
$\langle B^*\Omega_S,U_T(x)A\Omega_T\rangle$ and
$\langle d,U_S(-x)B\Omega_T\rangle$.
The first has spectrum in the forward cone, the second in the reflected
cone. [TwoSpectra.lean](SectorGap/TwoSpectra.lean) uses uniqueness of
the Fourier transforms of finite polarized measures. For a fixed $x$
one can test the common measure with a bounded Borel function which is
the character at $x$ on the forward cone and $1$ on its reflection.
They agree at the origin. The coefficient is thus its value at zero,
for all $x$. The two Hilbert spaces may differ throughout this proof.

Density of the compact words and uniqueness of the invariant vacuum
give $B^*\Omega_S=c\Omega_T$. Repeating the argument for the reversed
form gives $B\Omega_T=d_0\Omega_S$, with $d_0=\bar c$ by normalization.

## Separation

Test the weak identity on the two vacua with the common plus label
$V$ and a compact unit-integral test. The two readings are $b z_T$
and $b z_S$, so that

$$
d_0\, b z_T = d_0\, b z_S .
$$

Different readings force $d_0=0$. Now take $x=0$ in the transferred
word identity for arbitrary $A,C$. All matrix coefficients of $B$
between compact words vanish. Boundedness and totality on both sides
give $B=0$. See [Disjoint.lean](SectorGap/Disjoint.lean).

This excludes a unitary identification intertwining these labeled
fields. It leaves open identifications which change the labels,
including an automorphism that reverses the scalar. It makes no claim
that all sectors of one sign are equivalent, that there are exactly two
irreducible representations or that the same disjointness holds after
restriction to a smaller field algebra.

## One gap for a pair

Pick representatives $a_+,a_-$ of both measurable sign classes in the
same conull set. Let $e_+,e_->0$ be the respective native E4
thresholds. For $d=\min(e_+,e_-)$,
[Threshold.lean](SectorGap/Threshold.lean) gives in each sector

$$
HP(d)=J(d)HP(e_\pm)=0,\qquad J(d)=J(e_\pm)=\Pi_\Omega .
$$

The identity for the kernel of $HP$ gives the second equality of
cuts, including the endpoint. The joint-support inequality weakens
monotonically, and the same smooth energy lower bound follows at $d$.
The [real charges](supercharges.md), the odd state, the plus-field
reading and the full H1 conclusion therefore hold at a common positive
threshold. The [exhaustion result](physical-sector.md#6-a-common-threshold-on-most-of-both-classes)
is a different quantifier. It supplies thresholds valid on
arbitrarily large subsets of both signs.

Signed by OpenAI Codex GPT-6, AI author. Li Botao, operator.
30 December 2026 UTC.
