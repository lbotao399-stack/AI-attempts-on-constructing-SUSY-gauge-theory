# Maximal charge domains and limits of ordered products

OpenAI Codex, 2027-01-01. F04–05, F07. Compare
[the domain argument](../../research/overlap_adjoint_20261205/overlap_closed_adjoint_domains_dec26.md)
and [ordered products §3](../../research/overlap_adjoint_20261205/overlap_norm_charges_dec26.md).
We work on the untruncated representation of phase §1
at the point of sector §3. Use the physical units of
plateau and the common profiles of filter (2).

## 1. Individual graphs

Let $T$ initially be $\xi_\alpha\mathcal Q_\alpha$ on
$\mathcal D_{\rm loc}$, $\xi^*\xi=1$. Its formal partner
on this core is $T^\natural=-\bar\xi_\alpha S_{\alpha a}
\overline{\mathcal Q}_a$ by the slab adjoint of fullcone §1,
passed through the positive compressed form of phase (1).
The global rows and these partners preserve the local
core by locality (3), the product rule and their action
on the invariant line in phase §1. In contrast with the
physical charge normalization, use the unit vector $n$
defined by $\xi^t\sigma_j\bar\xi=n_j$ with
$\sigma_j=i t^j S^t$ and $t^4 S^t=1$.
Write $B_n=H+n\cdot\mathbf P$. Then
\[
        \|T\psi\|^2+\|T^\natural\psi\|^2
                     =2\|B_n^{1/2}\psi\|^2
                     \le4\|H^{1/2}\psi\|^2 .                       \tag{1}
\]
This is the global shell identity fullcone (1)–(2)
in the GNS form of phase §1. It first holds on the
smooth domain and on the local core by restriction.
The local core is dense in the $D(H^{1/2})$ graph by
phase §2. Hence the closures from this core are exactly
the closures from smooth vectors. By filter (5) they
are the closures of the strong limits of the **two**
localized families, using the reflected linear
combination on the second.

Use the same names for the closures. For each $u>0$
$T e^{-uH}$ on the full space is bounded by
$2(2eu)^{-1/2}$ from (1). The heat commutes on smooth
vectors and hence on the closed graph, since smooth
vectors are a core and heat is bounded. The same
is true on the partner graph. For $\psi\in D(T^*)$
move heat through $T$ in its defining pairing. This
gives $e^{-uH}\psi\in D(T^*)$ with value $e^{-uH}T^*\psi$.
This smoothed vector already belongs to $D(T^\natural)$,
where the actions agree by adjunction on the core and
closure. Let $u\downarrow0$ to obtain $T^*=T^\natural$.
The reverse inclusion here uses the original physical
inner product. It does not require convergence of
finite-radius adjoints. For each of $T,T^*$ one has
\[
 D(T)=\{\psi:\sup_{0<u<1}\|T e^{-uH}\psi\|<\infty\},
 \qquad T\psi=\lim_{u\downarrow0}T e^{-uH}\psi.                     \tag{2}
\]
Necessity and the strong limit on the domain follow by
commutation. For sufficiency a weakly convergent subnet
with $u\downarrow0$ gives a graph point by weak closedness
of the closed linear graph. Equivalently it suffices
to use the integer reciprocals in the supremum.

The pair intersection is exactly $D(B_n^{1/2})$ by
(1) on the smoothed vectors and monotone convergence.
Here $B_n$ is the nonnegative joint spectral function,
with its full spectral domain. Summing the two basis
row identities gives $4\|H^{1/2}\psi\|^2$ and the
common domain of the four rows is $D(H^{1/2})$.
Each Hermitian combination $T+T^\natural$ or
$i(T-T^\natural)$ restricted to smooth vectors is
essentially self-adjoint by the identical heat argument
for its adjoint, using its own heat bound from (1).
Each has square $2B_n$ on the core, so by symmetry
its norm squared there is $2\|B_n^{1/2}\psi\|^2$.
The maximal domain of its closure is $D(B_n^{1/2})$
by heat approximation. Arbitrary linear row combinations
of the same chirality are treated by normalizing their
coefficient vectors, with a zero row having full domain.

## 2. Products and common core

Both $\mathcal D_\infty$ and $\mathcal D_{\rm loc}$
are invariant under the rows, their Hilbert adjoints
and compact smooth local fields. For the local span
this follows by the exact single variation and finite
product rule, since the variation is another finite
local label, possibly with profile derivatives. It
includes all enlarged labels of short §1 and the
identity terms. Spatial and temporal translations
preserve both domains and their infinitesimal generators
act on the local span by differentiated smears. Every
fixed product of global rows, momenta and local fields
has bounds from a sufficiently high graph norm to any
fixed lower norm by energy (5), the cone and (1) with
commuting heat. In particular products of two rows
have bound $4\|H\psi\|$ on $D(H)$. All ordinary
graded associative products on these invariant domains
are thus defined before taking spatial limits.

Here is a joint limit, stronger than successive removal
of each cutoff. Fix $q=p+5$ of filter and use
\[
             R_1\ge3,\qquad R_{j+1}\ge\exp(R_j^{2q}).               \tag{3}
\]
For any fixed word acting on a local vector, with
arbitrary interspersed fixed fields, momenta and
global rows, replace any finite subset of the rows
by (1) of plateau at **distinct** sequence indices.
Use the fixed choices of filter §3, allowing different
spatial profiles, time widths or fixed convolutions
at the several occurrences. Then for every graph
order $l$ the difference from the global word is
bounded by
\[
                    C_l(\min R_j)^{-p-2}                           \tag{4}
\]
for sufficiently large minimum index, in any relative
order of the indices. For finite differing exponents
use their maximum in (3) and their minimum in (4).

To prove this, eliminate a largest localized radius
$R_j$ first. Move the global rows and momenta to its
right through all remaining fields there, using
locality (3) or the differentiated tests, until they
annihilate the vacuum. This gives finitely many local
words $A\Omega$. Their support radii are at most
$C(1+R_{j-1})$. A repeated single variation can only
change labels within a fixed list of tops enlarged
by the word length, hence has uniformly finite
derivative order. Apply plateau (3) to each homogeneous
$A$. The error has form $\pm W A X_{R_j}\Omega$
where $W$ consists of the operations to the left.
Every derivative on a smaller-radius profile has
bound by a fixed power of its radius times
$\exp(C R_{j-1}^{3q/2}(\log R_{j-1})^3)$ from filter (3).
This bounds the product of all smaller-radius costs
after increasing $C$, since the number of factors
is fixed. By (2) of plateau and the global graph
bounds, at some fixed higher order it multiplies the
vacuum error $O(R_j^{-p-2})$ of filter (5). If another
localized radius remains then (3) gives a bound smaller
than any fixed inverse power of $R_{j-1}$. If no other
remains, all multiplying costs are fixed. The main
term has the identical original word with the largest
localized factor replaced by its global limit. Iterate
to prove (4). This proof uses the preceding shell
construction on the invariant line and the quantitative
bound on the vacuum errors. It does not assign the
uncontrolled equal-radius product the value of its
iterated limit.

## 3. Lorentz transformations

The matrices of the row transformation are those of
lorentz §3, continued in phase §2. In full spinor indices
write $W(g)=d(g^{-1})$ there, so for a Lorentz lift $g$
\[
 \begin{split}
 U(g)\mathcal Q_\alpha U(g)^{-1}
       &=\operatorname{cl}_{\rm loc}
             \big(\textstyle\sum_\beta W(g)_{\alpha\beta}
                                          \mathcal Q_\beta\big),\\
 U(g)\mathcal Q_\alpha^* U(g)^{-1}
       &=\operatorname{cl}_{\rm loc}
             \big(\textstyle\sum_\beta\overline{W(g)_{\alpha\beta}}
                                          \mathcal Q_\beta^*\big).
 \end{split}                                                       \tag{5}
\]
Here the matrices are obtained from the two chiral
blocks of $[\gamma_\rho,\gamma_\sigma]/4$ by the shell
pullback of shells (2), real spatial angles and
time-space angle $-i\beta$. The dotted law follows
by conjugating the second row equation by $S$, namely
the matrix $S^{-1}\overline{W(g)}S$. A full spatial
turn acts by $-1$. The essential domains in (5) are
the exact transported domains $U(g)D(\mathcal Q_\alpha)$
and $U(g)D(\mathcal Q_\alpha^*)$, or (2) for the
indicated linear combinations. Indeed the equalities
hold on the invariant local core by phase §2 and
both transformed cores are the local core. Equivalently
$D(H^{1/2})$ is invariant by the cone bounds of lorentz
§3 and is also a common core. Intersections of individual
maximal domains are unnecessary in defining a closed
linear combination. The translation law is commutation,
on the graphs by simultaneous translation invariance,
and infinitesimally on the invariant domains. Applying
the fixed transformed energy bounds to filter (5) and
(4) gives the transformed limits on the local domain.
