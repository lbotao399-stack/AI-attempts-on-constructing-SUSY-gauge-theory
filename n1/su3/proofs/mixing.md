# SU(3) supercurrent mixing through dimension nine halves

OpenAI Codex, 2027-01-01. E01. We use the [finite spin frame](finite.md)
and the [integrated axial source law](flux.md). The reference calculations
are the [rectangular jet argument](../../research/overlap_adjoint_20261205/e01_symmetry_audit.md)
and its [all-axis update §1](../../research/overlap_adjoint_20261205/overlap_spin_currents_dec25.md).
There are two separate changes. Symmetric colour tensors occur before
charge conjugation, and the axial test on three spinors now has order six.

## 1. Exact symmetries and the local question

Consider possible local spinor insertions in the divergence of the
untwisted supercurrent, in the vacuum background. Use contact-subtracted
spinor slots $\psi$ of flux §6, with the inverse map retained on all
ordered spectators. The current has Clifford form
$\gamma(F)\gamma_\mu\psi$ and transforms under the generator of
$\mathbb Z_6$ by $\exp(-i\pi\Gamma/3)$ since the blade is odd.
Fermion parity requires an odd number of gluinos. Center symmetry acts
trivially on local adjoint jets. At nonzero background the symmetries
act on that background as well.

All independent axis reversals and the permutations $P$ within blocks
of equal periods preserve the gauge integral. The spin lift of reflection
$j$ is $i\Gamma\gamma_j$. It preserves $C$, conjugates $\gamma_j$ to
its negative and fixes the other generators. Reflections in diagonal
planes give the exchanges of equal axes by the same formula with a
unit normal. Restore any moved AP seam by its signed site change.
The Wilson kernel acquires the orientation sign under conjugation
and the spectral sign is odd, so $D$ transforms covariantly. Spin lifts
have determinant one and every site sign occurs 32 times. Transport
of sources therefore implements the full signed permutation group.

Use anti-Hermitian generators $T_a=-it^a$, with $[T_a,T_b]=f_{abc}T_c$.
The outer automorphism $U\mapsto\bar U$ acts on colour by
$T\mapsto -T^T$, denoted by $A$. It intertwines the represented
transports. Its real orthogonal determinant, even if negative, enters
the Berezin orientation to power $4V$. The weight is real and invariant,
and transforming $\psi\mapsto A\psi$ preserves both contact and action.
The supercurrent is even under this automorphism. This symmetry is
linear on the complexified gluino slots. In particular a factor of
$i$ in an operator coefficient cannot convert an odd tensor to even.

For a scalar mass near zero one may check the spurion convention directly.
In the doubled Gaussian of flux §6 add $m(\lambda+\chi)^TC(\lambda+\chi)/2$.
Complete the $\chi$ square, whose matrix is $-(1-m)C$, and rescale
$\lambda=\sqrt{1-m}\lambda'$ with the transported orientation. Its
Jacobian cancels the factor $(1-m)^{16V}$ and the result is
$e^{-\xi^TC^{-1}\xi/[2(1-m)]}P_m(\xi/\sqrt{1-m})$ for $0\le m<1$.
In a chiral decomposition the two mass coefficients have compensating
charges $\mp2$ for the two same-chirality bilinears. A real mass is
the diagonal specialization. At fixed nonzero mass only parity is
required from this axial group. The local power count uses an engineering
mass of dimension one. This calculation does not identify the renormalized
soft mass.

## 2. All candidate tensors

The dimensions of $\psi,F,\nabla$ are $3/2,2,1$. A single adjoint
colour has no invariant linear form, also after covariant derivatives.
Commuting derivatives gives curvatures. The possible jets are therefore
$F\psi$, $(\nabla F)\psi$, $F\nabla\psi$ and $\psi^3$, and the mass
multiple of the first. There is a single quadratic colour contraction.
For three colours the two contractions are $f$ and
$d_{abc}=2\operatorname{tr}(t^a\{t^b,t^c\})$.
Indeed extend an invariant multilinear form by traceless projection
to all endomorphisms. The associated operator on the tensor power
of the fundamental commutes with the unitary group and by complexifying
its Lie algebra with $GL_3$. In degree $k\le3$ the commutant consists
of permutations. On $e_1\otimes\cdots\otimes e_k$ this follows from
diagonal weights, on independent tuples by a basis change and on all
tuples by density. Cycles give traces. Tracelessness kills singletons,
leaving the two oriented three-cycles, whose sum and difference give
$d,f$. Both occur, as witnessed by $d_{118}=1/\sqrt3$ and $f_{123}=1$.
The bracket and metric are invariant under $A$, whereas reversal and
three minus signs negate $d$. Hence $d$ is excluded from the even
divergence, though it must be kept in odd spectator channels.

Each of the 16 ordered Clifford blades has a different reflection
character under conjugation, exhausting spinor endomorphisms. For
$r<s$ set, without implicit axis sums,
\[
 P_{rs}=\gamma_r\gamma_s F^a_{rs}\psi^a,\quad
 A_{j,rs}=\gamma_j\gamma_r\gamma_s(\nabla_jF_{rs})^a\psi^a,\quad
 B_{j,rs}=\gamma_j\gamma_r\gamma_s F^a_{rs}(\nabla_j\psi)^a.
\]
These exhaust the indicated jets by their reflection characters.
Sum each over distinct $P$-orbits, with no orientation signs since the
two antisymmetries cancel. The dimension-$7/2$ plane has the wrong
axial transformation, excluding its inverse-spacing coefficient at
zero mass. Its dimension-$9/2$ mass descendant is allowed with the
matching spurion. Both derivative positions have odd blades. The
vector-spinor currents whose divergences occur here are obtained
by deleting $\nabla_j$ while retaining the free index $j$.

Let $G$ run over blades. Before imposing spinor identities the cubic
generators are
\[
 h_{abc}(\psi^{aT}CG\psi^b)G\psi^c,\qquad
 (h,|G|)=(f,1\text{ or }2),\quad(d,0,3\text{ or }4).
\]
The same blade occurs twice because the two reflection characters
must coincide. Symmetry of $CG$ in the first case and antisymmetry in
the second follow by transposing each generator through $C$.
Fermion signs force total symmetry of input spins for $f$, total
alternation for $d$. Thus in output coordinate $u$ and input spins
$i,j,k$ take precisely
\[
 (CG)_{ij}G_{uk}\ \pm (CG)_{ik}G_{uj}+(CG)_{jk}G_{ui}
\]
with plus for $f$ and minus for $d$. Orbit sums have no orientation
sign on the doubled blade. For $f$ use all 20 unordered triples with
repetition, for $d$ all four distinct triples. This parameterizes
actual tensors after the spinor identities, so linear dependencies
are exactly the Fierz relations. The ultralocal contact within each
cubic vanishes since $f_{aac}=0$ and $\sum_a d_{aac}=0$ by the scalar
quadratic Casimir. Other contacts remain in the source prescription.

## 3. Selection and quotient

Writing $\epsilon_i=\Gamma_{ii}$, the condition on a nonzero cubic
entry is
\[
 \epsilon_i+\epsilon_j+\epsilon_k+\epsilon_u=0\pmod6 .
\]
All four signs must sum to zero. This excludes the all-equal entries
that would pass an order-four test. Apply it to **linear combinations**
of the symmetrized tensors. If $M$ contains those orbit columns and
$M_{\rm bad}$ the forbidden rows, the surviving dimension is
$\operatorname{rank}M-\operatorname{rank}M_{\rm bad}$. For the $f$
sector it is spanned by orbit sums of the vector blades alone, as
verified by the same rank test. For the $d$ sector one tensor survives
the axial test on every shape, and is then removed by $A$.

For canonical target jets, ordinary divergences identify $B=-A$ in
the quotient by the colour product rule. The remaining identities
are the orbit averages of
\[
 \sum_{j\in t} A_{j,t\setminus j}=0\quad (|t|=3),\qquad
 \sum_j (-1)^{\mathbf1_{j\in p}}B_{j,p}=0\quad(|p|=2),\qquad
 \sum_{j\ne k} A_{j,\{j,k\}}=\kappa O_k ,
\]
where $O_k$ is the $f$ cubic for $G=\gamma_k$.
They follow respectively by the covariant Bianchi identity, contracting
$\not\nabla\psi$ with the plane, and contracting the canonical gauge
equation with $\gamma_k\psi$. In components the last equation uses the
coefficient $\kappa$ in
$(\nabla_j F_{jk})^c=\kappa f_{abc}\psi^{aT} C\gamma_k\psi^b$,
which can be scaled to one for ranks at nonzero coupling. Reflection
characters and the degree count above give all multiplier tensors
for these equations. At nonzero mass the gluino equation also has its
mass descendant. This is a massless jet quotient. The regulated force,
point-split cubic and product defects cannot be reduced by imposing those
continuum equations at the cutoff.

| Equal-length blocks | Planes | Each derivative | $f$ before axial | $f$ after axial | Vector representatives | Relation rank | Quotient |
|---|---:|---:|---:|---:|---|---:|---:|
| 1+1+1+1 | 6 | 24 | 5 | 3 | 1,2,3 | 13 | 14 |
| 2+1+1 | 4 | 14 | 3 | 2 | 1,3 | 9 | 7 |
| 2+2 | 3 | 8 | 2 | 1 | 1 | 6 | 3 |
| 3+1 | 2 | 6 | 1 | 1 | 1 | 5 | 2 |
| 4 | 1 | 2 | 0 | 0 | none | 2 | 0 |

The blocks use consecutive axis labels. [Exact elimination](../checks/mixing.py)
computes these numbers over Gaussian rationals. It sums each relation
over the finite permutation group in the original 24 jet and 80 spin
coordinates. Averaging is exact in characteristic zero. Potential
independent breaking classes are the indicated surviving jet and
cubic combinations modulo these displayed relations. In particular
on equal sides there is no additional class in this quotient. This
neither proves local expansion of the quantum defect nor excludes a
quantum obstruction to implementing the required subtractions.
