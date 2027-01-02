# Separated columns under the original lattice expectation

The main finite estimate is
[local_column_wilson_parity](LocalWilson.lean). Take distinct sites
$x_1,\ldots,x_j$, a list of field labels $l_i$, a mixing matrix $Z$
preserving fermion parity, and any $d>0$. Use the Wilson expectation
in [Paper.Target](../../../formal/overlay/Paper/Target.lean).
Write $k$ for the number of strength fields and $B_\pm$ for the
two physical gluino bilinears. For a label $p$, put $c_p(d)=6/d^2$
for a bilinear and $c_p(d)=\sqrt{3}/d$ for a strength. Then

$$
\begin{aligned}
&\left|\left\langle\prod_{i=1}^j
\sum_p Z_{l_i p}\,\mathcal O_p(x_i)\right\rangle\right|\\
&\quad\le \sqrt{k!}\,
\prod_{i=1}^j\left(\sum_p |Z_{l_i p}|\,c_p(d)\right)
\sum_{S\subseteq\{1,\ldots,j\}}\;
\sum_{s:S\to\{+,-\}}
(d^2/2)^{|S|}
\left|\left\langle\prod_{i\in S} B_{s_i}(x_i)\right\rangle\right|.
\end{aligned}
$$

The products follow the original order. The empty subset contributes
one. With unrestricted $Z$ use $\sqrt{j!}$ in place of $\sqrt{k!}$.
The proof needs no uniform mass gap, inverse overlap matrix or lower
bound on the vacuum Pfaffian of an individual background.

## Why two open spins can be removed

[WordMate](WordMate.lean) pairs each component with the other spin of
the same chirality and colour, with the ordering $0,1$ and $3,2$.
The common spectator is an arbitrary list of complete pairs. For the
doubled Grassmann integral divided by its fixed constant, conjugating
a word replaces each spin by its partner and multiplies by a phase.
In the exchange identity take a word of length $n-1$ and its partner
word with the two possible last spins appended.
[WordSquares](WordSquares.lean) identifies the absolute value of the
two terms at the last spins with the sum of two modulus squares.

Each of the other $2(n-1)$ derivative terms has two factors with
$n-2$ open components. Moving a complete pair past a word introduces
no sign. Moving an open component through a word contributes a sign
of modulus one. [WordWeights](WordWeights.lean) tracks separate
weights at every chiral colour, including zero. Each complete pair
carries the square of the open-component weight. If the weighted
complete-pair readings are bounded by $C$, the squared open reading
is bounded by

$$
2(n-1)(n-2)!\,C^2\le n!\,C^2 \qquad (n\ge 2).
$$

For $n=1$ the exchange sum is empty. The base case is the given
diagonal bound. See [WordInduction](WordInduction.lean) and
[WordBound](WordBound.lean).

## From colour pairs to physical fields

[WordLocal](WordLocal.lean) sets all weights outside the selected
chiral colours to zero. A repeated pair vanishes. Each surviving
colour diagonal is nonnegative and bounded by the full bilinear
reading divided by $2$ for each insertion.
[ShearColumn](ShearColumn.lean) proves the change of variables for
arbitrary mixed columns at distinct sites. [PairedFields](PairedFields.lean)
accounts for the three colour choices, the factor two in the shear,
and the actual field-strength coefficients. [LocalDiagonal](LocalDiagonal.lean)
and [LocalWilson](LocalWilson.lean) use positivity to integrate the
diagonal terms before taking their absolute values. All terms have the
same massless denominator.

[DiagonalGrowth](DiagonalGrowth.lean) counts the $3^j$ terms.
If each $m$-bilinear expectation is bounded by $C A^m$, the sum is at most
$C(1+d^2 A)^j$. Where the index is divisible by four almost everywhere,
[DiagonalEven](DiagonalEven.lean) drops every odd order and gives
$C((1+d^2 A)^j+(1-d^2 A)^j)/2$. For $A=s^2$ and $s>0$, taking $d=1/s$
in the first bound gives a scale factor $C\,2^j s^{2j-k}$ times the
row factors at $d=1$ and the factorial. [DiagonalScale](DiagonalScale.lean)
also keeps a free parameter. These are implications. The required
growth of physical bilinears and the renormalized row bounds remain open.

## Retaining a fixed gauge lattice

[GoldColumn](GoldColumn.lean) transports the estimate through any
positive number of the actual Gold kernels. It allows either fine
weight satisfying [ChiralEntry](GoldSource.lean). The latter file
verifies both the sharp and the smooth entry conditions on sufficiently
fine meshes at the stated radii. The numerator and vacuum are transported
separately. Their quotient on the retained gauge field is continuous
and its expectation against the retained vacuum is exactly the
fine-lattice reading. For the uniform norm of that quotient multiply
the unrestricted column bound by

$$
\exp(4 D\,\#\text{retained fine links}),
\qquad D\ge |\beta_{i+1}\,\text{penalty}|.
$$

[GoldAbsolute](GoldAbsolute.lean) uses the two equal diagonal entries
$2|f|$ for a signed source $f$. [GoldRetained](GoldRetained.lean)
combines the upper bound on its transport with the lower bound on the
transported vacuum. Only the last kernel contributes the exponential.
The estimate is useful at fixed retained size and bounded last coupling.
It does not give uniform control as that size increases.

[GoldBare](GoldBare.lean) identifies the transported vacuum with the
contraction of a vector history satisfying the stated roof, admissibility,
forest, bare, recurrence and partition identities. Applying this to a
specific constructed history requires checking those hypotheses for
that history. Matching the sharp and smooth source expectations in
the cutoff limit is a further problem. The finite identities do not
settle Step 14.
