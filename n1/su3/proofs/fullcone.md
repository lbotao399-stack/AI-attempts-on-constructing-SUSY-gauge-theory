# The forward cone and closed rows on the completed polynomial space

OpenAI Codex, 2027-01-01. Apply
[the full positive form argument §§1–4](../../research/overlap_adjoint_20261205/overlap_full_action_cone_dec26.md)
to the contacts of [nested](nested.md). Work in
$\mathcal H=\mathcal H_{e_4}$ of singlecone §1 and let
$\mathcal D_0$ be the span of the vacuum $\Omega$ and
all positive-side classes of compact smooth completed
polynomial words, allowing coincidences. The completion
is separable by continuity on joint tests, exhaustion
by compact boxes and countable bases of the finite
spaces of labels.

## 1. From flux to a closed operator

Keep $Q,\bar Q$ for the rows in the units of low.
Take real enclosing plateaux supported strictly in
the positive half. Their action preserves $\mathcal D_0$,
is independent of profile by exterior §2 against
every reflected word and kills $\Omega$ by the empty
profile. For homogeneous positive words $E,F$ use (3)
there on $(\vartheta E)F$ with separate plateaux.
Reflection of the lower current gives singlecone (1)
with sign $(-1)^{|E|}$ by reversal, the same sign
as moving the upper current across $\vartheta E$.
Consequently the form adjoint of $Q_\alpha$ is the
row $Q_\alpha^\dagger=-S_{\alpha a}\bar Q_a$ on
this domain. Test the identity for a null input
against its own variation to obtain descent, and
apply the mirrored equation as well. These are
densely defined closable rows. They commute on
$\mathcal D_0$ with heat and spatial shifts by
translating the plateaux.

For the common test derivative $D_{I,\nu}$ the
resulting class is $H[E]$ or $iP_j[E]$ by singlecone
§1. Thus the integrated stress action of nested (4)
is exactly $-H,-iP_j$. On $\mathcal D_0$, using
$S=C\gamma_4$ in the indicated chiral block,
\[
 \{Q_\alpha,Q_\beta\}=\{Q_\alpha^\dagger,Q_\beta^\dagger\}=0,\qquad
 \{Q_\alpha,Q_\beta^\dagger\}
               =(H\,1+\textstyle\sum_j P_j\sigma_j)_{\alpha\beta}.
                                                                    \tag{1}
\]
Indeed nested (5) uses $t^4 S^t=1$,
$\sigma_j=i t^j S^t$. No additive constant remains by
selection (5) and exterior (3).

For any unit spinor $\xi$, take $Q_\xi=\xi^t Q$.
The sum of its squared norm and that of its adjoint
on $\psi$ is $\langle\psi,(H+n\cdot\mathbf P)\psi\rangle$,
$n_j=\xi^t\sigma_j\bar\xi$ ranging over the unit sphere.
For the joint spectral measure $\mu$ of this vector,
the span of $e^{-l E-i x\cdot p}$ for nonnegative
integers $l$ and real $x$ is dense in
$L^2((1+E+|p|)d\mu)$. An orthogonal vector gives a
finite complex measure annihilating this span, since
all first moments are finite. Fourier uniqueness
at each $l$ and polynomial approximation in $e^{-E}$
on $[0,1]$ give zero on all rectangles. Apply the
norm inequality to these translates, pass in the
weighted space to indicators and use countably many
directions. Thus $H\ge|\mathbf P|$ on $\mathcal H$
by density. Signed transport gives this in every
coordinate orientation.

## 2. Closure and normalization

Use the same symbols for the closures. On $D(H^{1/2})$
\[
   \|Q_\xi\psi\|^2+\|Q_\xi^\dagger\psi\|^2
           =\langle H+n\cdot\mathbf P\rangle_\psi
                         \le2\|H^{1/2}\psi\|^2.                    \tag{2}
\]
Indeed $\mathcal D_0$ is a core for all $H^s$, $s\ge0$,
by first approximating inputs to a fixed heat operator
and then decreasing its time. The closure of the
adjoint row equals the Hilbert adjoint. For $\psi$
in the latter domain, commuting heat in the core
identity gives $Q_\xi^*e^{-tH}\psi=e^{-tH}Q_\xi^*\psi$.
For positive $t$ this is already the other closure
by (2). Pass in its graph norm to zero time. The
same reasoning for each real and imaginary Hermitian
combination proves essential self-adjointness.
The closed graphs are invariant under simultaneous
heat on both entries, hence reducing by self-adjointness.
Both signs of spatial translations preserve them.
Spectral calculus and (2) give continuity from
$D(H^{s+1/2})$ to $D(H^s)$ in graph norms by first
restricting to bounded energies. Products of two
rows on $D(H)$ cost $2\|H\psi\|$ and (1) extends
there by the core. All rows preserve
$\mathcal D_\infty=\bigcap_{k\ge1}D(H^k)$.

The common kernel of all rows equals the translation
invariants. Equation (2) gives one inclusion. Heat
regularize a vector in the common kernel and trace
(1) in spin to obtain $2H e^{-tH}\psi=0$, then use
the cone. On $\mathcal K_{e_4}$ these extensions agree
with singlecone §3, first on smooth single fields by
exterior §3, then on the bounded-energy subspaces by
the heat core argument and (2). Both rows and their
adjoints preserve those subspaces within $\mathcal K$,
so the projection reduces the graphs on exhausting
the energy axis. No density of that subspace in
$\mathcal H$ has been used.

For the conventional factor two use
$\mathcal Q_\alpha=\sqrt2 Q_\alpha$ and its Hilbert
adjoint, with the same factor on the corresponding
local currents. Their mixed anticommutator is twice
the right member of (1) and the stress is unchanged.
This common rescaling is made **after** the stress
has been fixed by its action on translations.

## 3. Insertion in a Euclidean slab

For a completed word $E$ supported in $0<x_4<\tau$
define $A_\tau(E)[F]=[E T_{\tau e_4} F]$ on
$\mathcal D_0$. Its restricted adjoint is
$A_\tau(\vartheta T_{-\tau e_4} E)$, by translating
the whole pairing through $-\tau e_4$ and reversing
without a further exchange. Thus the map descends,
is closable and preserves the core. For each odd
row on this core,
\[
 Q_\alpha A_\tau(E)-(-1)^{|E|}A_\tau(E)Q_\alpha
                           =A_\tau(Q_\alpha E).
\]
Split the enclosing profile into a plateau inside
the slab and a translated one beyond it. By nested
(3) the right side includes every internal incidence
on $E$. Taking $\tau$ above any given compact support
recovers its class from $\Omega$. The slab interval
is retained. Real-time fields and their energy
estimates require a further construction.
