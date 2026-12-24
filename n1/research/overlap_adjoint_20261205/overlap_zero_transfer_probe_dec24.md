# Changing all copies of an interval with the spectral matrix present

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.2 and C18. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the laws (1)–(4)](overlap_zero_transfer_laws_dec24.md)
and [windows (1)–(4)](overlap_zero_transfer_windows_dec24.md)
through **71b1697c9f972b15b3c7a85b6de22d5dc1704fdc**.
Keep translation invariant $P$ and the independent positive
test $B_t=t^2/(A^2+t^2)$ throughout. Use the same $S,M,\mathcal A$
and $L,\delta,\eta$. Put
$$
     d=\lceil C_1\beta/s\rceil,\qquad \eta'=\beta^{-56/25}.
$$

## 1. A union of cuts

Use $m'$ disjoint axial intervals forming $E_1$, each flanked
on each side by a buffer of $d$ slices, their union denoted
by $I$. Take the remaining $m'$ intervals as $E_2$.
Suppose every interval in either exterior has at least $d$
slices. Allow changes of links only in $E_1$ at distance
at least $d/4$ from $I$. Then $E_1 B_t E_2$ differs from
a block of norm at most two and rank $r'$ by a matrix $E$
satisfying for any fixed $C_3>0$ and suitable $C_1$
$$
 \boxed{\begin{aligned}
 \|E\|+(m' N^3)^{-1}\|E\|_1&\le C e^{-C_3\beta},\\
 \mathbb E_P r'&\le C m' N^3\eta'.
 \end{aligned}}                                                     \tag{1}
$$
Here $\|\cdot\|_1$ is trace norm. The $E_2,E_2$ block
is the sum of a common matrix independent of the changed
links, a positive matrix of norm at most two and rank at
most $r'$, and an error with the same bounds.

Use [the two cuts (1)–(2)](overlap_joint_cut_dec24.md),
blob **9ed2b328ed52ee54dd09d43f0651df929c95f580**,
with the following changes. In each Hermitian term of
binomial order $l>C_2\beta$ keep just the compressions
to the deep parts of $E_1$ and $E_2$ at distance greater
than $2l+1$ from their complements. The complement of
these two deep parts has rank at most $C m'N^3(d+l+1)$.
The short terms and each deep compression have the same
range and exponential norm bound as there. Summing their
tails gives for the resulting $\widetilde A$ and
$K=\widetilde A^2+t^2$,
$$
 \|K-A^2-t^2\|+(m'N^3)^{-1}\|K-A^2-t^2\|_1
                                    \le t^2 e^{-C_3\beta}.
$$
The buffer compression $K_I$ and its boundary blocks
use only the short terms, at total range at most
$4\lceil C_2\beta\rceil+2<d/10$. A term starting or
ending in $I$ cannot reach a deep endpoint of a long
term in one such short factor. The exterior cross block
vanishes before eliminating $I$.

As in cuts §2, the weighted inverse split on the whole of
$I$ uses the distance from all ends facing $E_2$.
The other ends have distance at least
$d-2(4\lceil C_2\beta\rceil+2)-2$ from these supports
since both exterior lengths are at least $d$. The bound
on $\|e^{cs\varphi}\widetilde A e^{-cs\varphi}-\widetilde A\|$
for one-Lipschitz $\varphi$ is $Ccs$, independent of
the number of components by absolute row and column sums.
By laws (3), the ordered eigenvalue comparison and
$|\Phi'(y)|\le3/y$,
$$
 \mathbb E_P\operatorname{Tr}\Phi(K_I)
          \le C m'N^3d(\beta^{-3-2\epsilon}+e^{-C_3\beta}).
$$
Use [inverse splits (3)](overlap_thermal_probe_log_dec24.md)
at $h=\beta$ and $\omega=s$. Across the buffer the small
part costs $Cs^{-2}\exp(\beta-csd/2)\le t^2e^{-2C_3\beta}$
in norm and the remaining part has rank at most
$C\operatorname{Tr}\Phi(K_I)/\beta$. Choose $C_3$, then
$C_2$, then $C_1$ as in cuts §2. The exterior Schur
complement
$$
       \begin{pmatrix}L_1&F\\F^\dagger&L_2\end{pmatrix}
          \ge t^2,\qquad F=-K_{E_1 I}K_I^{-1}K_{I E_2}
$$
has $F,L_2$ common to all changes. Truncate $F$ at the
displayed small norm, retaining rank $r'$. For its discarded
trace norm multiply by $24m'N^3d$. Invert using the lower
bound $t^2(1-e^{-2C_3\beta})$ after truncation and multiply
by $t^2$. The two inverse differences have the indicated
norm and trace norm errors by the inverse identity.
The off-diagonal inverse factors through the retained
block and the $E_2$ diagonal is $t^2 L_2^{-1}$ plus a
positive term factoring through that same block by
Schur inversion. This proves (1), since
$d\beta^{-4-2\epsilon}\le C\eta'$. Only the test height
was used in these inverses.

## 2. One passage

Take the $L$-bond windows at a fixed start, on one
transverse parity and all $M$ copies, writing $X$ for
their union and $W$ for its full complement. Use two
columns $v,w$ of norm at most one formed by signed
transports of fixed data, one path per occupied site.
Every path in $v$ traverses the same specified window
on one line once without another visit to its bonds.
No path in $w$ uses that window. Assume every path uses
at most $q$ of the free lines including the copy index.
For $q\ge1$,
$$
          \boxed{|\mathbb E_P\langle v,B_t w\rangle|
                                      \le C(1+q)\sqrt\delta .}      \tag{2}
$$
Draw two fields of law $P$ agreeing off $X$. Use (1) at
$m'=M$ with $E_1$ the window slabs extended by $d$ on
each side. The spacing $S$ fits these intervals and buffers.
Since $B_t^2\le B_t$, dropping everything except $E_2 B_t E_2$
costs in mean squared Hilbert–Schmidt norm at most
$$
 2\mathbb E_P\operatorname{Tr}[(1-E_2)B_t(1-E_2)]
                        \le C\mathcal A d\beta^{-4-2\epsilon}.
$$
On the remaining block subtract the common part.
Use (1) and $\|E\|_{\rm HS}^2\le\|E\|\|E\|_1$ on both
errors. Thus the expected squared Hilbert–Schmidt difference
of the two $B_t$ matrices is bounded by $C\mathcal A\eta'$.

Conditionally on the field draw a centered circular complex
Gaussian $z$ of covariance $2\,1+B_t$. Take the two copies
of the field conditionally independent given $W$ in the last
estimate. By [one passage §§1–3](overlap_thermal_probe_passage_dec24.md),
blob **657eb0f3826c08a8e6433424522fb662c28a1194**,
convexity and the Gaussian divergence formula give
$I_P(X:z\mid W)\le C\mathcal A\eta'$. Revealing $z$
therefore increases the conditional divergence from the
pure window product to at most $C\mathcal A(\delta+\eta')$
by windows (2). This is a joint probability experiment,
without changing the law of the gauge links.

For completeness, in independent uniform priority order
over the $\mathcal A/2$ lines, the integrated chain increments
are equal by parity-preserving transverse translations and
axial translation by $S$ with the spin seam restored.
The increment of the specified line integrated over its
priority is at most $C\delta$. At priority $u$ fill later
lines with their pure factors at $W$ and compare keeping
or replacing the specified line in
$\langle v,z\rangle\langle z,w\rangle-2\langle v,w\rangle$.
Both second moments are bounded because the replacements
can be made independently of the Gaussian at the original
field, whose covariance has norm at most three. Cauchy–Schwarz
on the difference of square roots of the two probability
densities bounds the integral in $u$ of the squared
expectation difference by $C\delta$. The difference is a
polynomial of degree at most $2q$, as each site pair sees
at most $2q$ priority comparisons. Legendre evaluation at
one costs $2q+1$ in norm. At that endpoint $B_t$ is still
evaluated at the original field. The pure replacement
leaves an adjoint mean bounded by $Ce^{-c L/\beta}$ on
lines with at least half good bonds. On failure use one
and its probability from windows §2. This proves (2).
The absolute value here is after expectation.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
