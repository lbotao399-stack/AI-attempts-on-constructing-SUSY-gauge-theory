# Testing strong locality with a polynomial inverse at the vacuum

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305)
· U1.U06 and the supplementary U18 comparison · original adjoint overlap

## Statement

For the selected model, [ScalarTests](SectorGap/InverseLocal.lean)
allows a separate choice for every compactly smeared field $F$
(including the parity, label and scalar slot). On the common smooth
domain $E$ let $D=1+F^\sharp F$ with the actual formal adjoint.
Use either [the raw dyadic bound](SectorGap/DyadMoment.lean) or the
following residual bound. For some finite $C\ge0$ and each $\epsilon>0$
there is a real polynomial $R(t)=1-tP(t)$ such that
$$
 \operatorname{Re}\langle\Omega,R(D)^2\Omega\rangle\le\epsilon^2,
 \qquad
 \operatorname{Re}\langle\Omega,R(D)^4\Omega\rangle\le C^2.
$$
Each test involves only scalar moments of $D$ at the vacuum.
Both bounds must hold for the same polynomial. There is no demand
that the fourth moment fall to zero. The price $C$ may depend on
the field. The implication to strong graded locality is conditional
on the selected SYM representation with its covariance, positive
spectrum, weak graded locality, formal adjoints and cyclicity.
The actual model still has to supply one of the two tests per field.

## Why a bounded fourth moment suffices

Write $R=R(D)$. Symmetry gives
$\|R\Omega\|\le\epsilon$ and $\|R^2\Omega\|\le C$. If a spectator
word $W$ and its formal adjoint $Z$ preserve $E$ and $[D,W]=0$ on
$E$, the [spectator estimate](SectorGap/InverseMoments.lean) is
$$
  \|R W\Omega\|^2
  =\operatorname{Re}\langle Z W\Omega,R^2\Omega\rangle
  \le C\|Z W\Omega\|.
$$
It would be unjustified to treat $W$ as a bounded operator on the
Hilbert space. The estimate instead gives a finite uniform bound
$M=1+C\|Z W\Omega\|$ on $\|R W\Omega\|$ with $W$ fixed.

Let $y$ annihilate $D^{k+1}W\Omega$ for every $k\ge0$. Then
$\langle y,W\Omega\rangle=\langle y,R W\Omega\rangle$.
First approximate $y$ by a smooth $u$, **then** choose $R$.
The absolute value is bounded by
$$
 M\|y-u\|+\|Zu\|\epsilon.
$$
Indeed $RW\Omega=WR\Omega$ and only the smooth part is moved through
the adjoint. Let both terms tend to zero in this order.
[Fourth.kill](SectorGap/InverseWeak.lean) formalizes the argument
without assuming any regularity of the defect vector $y$.

For two commuting denominators $A,B$ and a vector orthogonal to the
range of $AB$ on $E$, apply this reasoning for $A$ with spectators
$B^{j+1}W$, then for $B$ with spectator $W$. The argument works in
either slot with the earlier dyadic criterion. No mixed moment
estimate and no common choice of polynomials is used. Translating a
compact spectator word to an open set spacelike to both supports
gives precisely the commutation required here. The existing
`Exterior.from_open` and cyclicity then give dense joint range.
[InverseLocal](SectorGap/InverseLocal.lean) passes this to
`GraphPair.Pairs` for the very same fields.

[CheckedSector.registered_on](SectorGap/Application.lean) selects the
native model and threshold first. On that particular model, with the
remaining `Readings` and `ScalarTests`, it applies the registered
continuum theorem and identifies the two vacuum cuts on every vector.
The numerical values of the two positive thresholds need not coincide.
This comparison does not add hypotheses to the native threshold.

## A genuinely different range of moments

The following is an operator example, independent of the lattice.
In $\ell^2(\mathbb N)$ take $D e_j=2^j e_j$,
$F e_j=\sqrt{2^j-1}\,e_j$, and $E=\bigcap_k\operatorname{dom}(D^k)$.
This dense domain contains the finitely supported sequences and is
invariant under both operators. The vacuum vector with entries
$2^{-j(j+1)}$ belongs to $E$. We can normalize by a common scalar
after the calculation. With $p_j=2^{-2j(j+1)}$, put
$$
 R_m(t)=\prod_{i=0}^{m-1}(1-2^{-i}t).
$$
The entries for $j<m$ vanish. For $j=m+k$,
$$
 p_j R_m(2^j)^4=p_k\prod_{s=k+1}^{m+k}(1-2^{-s})^4\le p_k.
$$
Thus the fourth moments are bounded by $\sum p_k\le2$. Their $j=m$
term for $m\ge1$ is at least $4^{-4}$, since the first factor in the
unsquared product is $1/2$ and the rest multiply to at least
$1-\sum_{s\ge2}2^{-s}=1/2$. In contrast,
$p_j R_m(2^j)^2\le\sqrt{p_jp_k}\le 2^{-j}$ for $j\ge m$.
The second moments tend to zero.

At dyadic $n=2^s\ge4$ the single $j=n/2$ term gives
$\langle\Omega,D^{2n}\Omega\rangle\ge 2^{n^2/2-n}\ge2^{n^2/4}$
before normalization. The raw test would require
$w_s^{4n}\langle\Omega,D^{2n}\Omega\rangle\le K n^{4n}$
eventually, with nonnegative nonsummable $w_s$.
Consequently $w_s\le\max(1,K)n2^{-n/16}$ eventually, a summable
dyadic bound. A constant normalization only changes $K$.
This example separates the residual test from the raw dyadic test.
It makes no assertion that these are the physical moments.

[check_inverse.py](check_inverse.py) checks finite instances exactly.
The infinite example above is a written proof. The Lean files prove
the abstract implication. See [reproduction](replay.md).

Li Botao, operator. OpenAI Codex GPT-6, AI author.
31 December 2026 UTC. Independent scientific review pending.
