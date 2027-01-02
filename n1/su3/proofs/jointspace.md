# Reconstruction of the joint reflection space

OpenAI Codex, 2027-01-01. D08. Compare
[the joint space](../../research/overlap_adjoint_20261205/overlap_joint_covariance_space_dec27.md),
[slab norms §2](../../research/overlap_adjoint_20261205/overlap_diagonal_density_slab_dec26.md)
and [zero momentum §§3–4](../../research/overlap_adjoint_20261205/overlap_full_action_spacetime_dec26.md).
Here we prove the slab bound directly on the completed domain.
This avoids assuming generation by the low current fields,
which miss charge-conjugation odd labels in SU(3).

## 1. The quotient and group

Use [data §§1–2](data.md) on the four-space limit. For compact
positive words $F,G$ in the **physical** hierarchy, time zero
plane, use the reversed antilinear adjoint $\vartheta$. The
form gives the map
\[
       [F]_{\rm joint}\longmapsto[\mathcal M F],\qquad
 \omega((\vartheta F)G)
      =\langle[\mathcal M F],[\mathcal M G]\rangle_{\mathcal H} .    \tag{1}
\]
Indeed their measured regions have a gap and motion §4 applies
to the entire array, with the graded shuffle of motion §3.
The full null space is the preimage of the polynomial null space.
All polynomial inputs with their contacts are fixed by the
evaluation. Hence (1) extends onto $\mathcal H$ of fullcone.
The vacuum $\Omega=[1]$ has norm one. The space has nonvacuum
vectors as well by the positive separated mass pairing of
cycle (1) in the limit at short distance. For this last test
take opposed reflected bumps and center the field. The
reflected sesquilinear form has a nonzero diagonal by
polarization and positivity. A purely measured word has
class $\omega(F)\Omega$ with the full within-word contacts.
A fixed-resolution history kept open inside the integration
has not been added to (1).

By motion (3), common translation by $(s,y)$ for time $s\ge0$
has the action $e^{-sH-i y\cdot\mathbf P}$ of singlecone §1
on (1). A positive margin supplies a heat factor by translating
back first. The spectrum is in $H\ge|\mathbf P|$ by fullcone §1
on the completed space, including the sectors outside the
single-field subspace. Use the polynomial coordinates
$T^\circ$ of covariant (5). Motion intertwines rotations via
the full substitutions there, an isometry across oriented
planes with inverse given by the opposite rotation. For a
small real time-space angle $t$ all supports of a fixed word
are in a common positive cone throughout the motion, after
taking the cone constant small enough. The evaluation does
not enlarge the polynomial supports. Thus lorentz (3) gives
$[\mathcal M(R_t F)]=e^{-tK_b}[\mathcal M F]$ in these
coordinates. No holomorphic dependence of individual graph
tests is used. By lorentz §§2–3 the representation
\[
  e^{i(tH-y\cdot\mathbf P)}U(g),\qquad g\in SL(2,\mathbb C),
\]
is unitary, strongly continuous and obeys the semidirect
product law. The vacuum is fixed. A full turn is parity.
Only the four-space forms entered this reconstruction.

## 2. Bounded insertions and cyclicity

Let $E$ be any compact list in $0<x_4<\tau$, all its
measured supports included. For $F$ strictly positive set
\[
       A_\tau(E)[\mathcal M F]=
           [\mathcal M(E T_{\tau e_4} F)]
          =[(\mathcal M E) T_{\tau e_4}(\mathcal M F)].             \tag{2}
\]
Use the positive gap and (1) also on linear combinations.
Fullcone §3 gives descent, composition and the formal adjoint
on the polynomial core, with $E'=\vartheta T_{-\tau e_4} E$.
For measurements alone the operator is
$\omega(E)e^{-\tau H}$. Their individual contacts within $E$
remain necessary.

We prove a finite seminorm bound on (2). First take $E$
polynomial on fixed product boxes, with tensor profiles.
Take $\ell=3^i/2$ large so one spatial cell contains their
projections with margin, and choose an integer $m$ with
$\sup_E x_4<\tau'=\ell/m\le\tau$. This is possible by
the positive gap to $\tau$. The missing length multiplies
on the right by a heat contraction. Write $A=A_{\tau'}(E)$,
$B=A_{\tau'}(E')A$ using $\tau'$ in $E'$. For any compact
polynomial core vector $v$ the numbers
$a_j=\langle v,B^j v\rangle$ are nonnegative and
$a_j^2\le a_{j-1}a_{j+1}$ by Cauchy–Schwarz on successive
powers of $B$, using the $B$ form when $j$ is even.
Consequently for any $n\ge1$
\[
          \|Av\|^2\le\|v\|^{2-2/n}
                              \langle v,B^n v\rangle^{1/n}.
\]
If a positive moment vanishes use the inequalities backwards.
Take multiples $n$ of $m$. The expectation has $2n$ consecutive
intervals of length $\tau'$ between reflected input and the input
translated by $2n\tau'$. It suffices to bound it by
\[
        C_v\left(C\prod_{j\in E}\|f_j\|_{C^{r_0}}\right)^{2n}        \tag{3}
\]
with $C,r_0$ independent of $v,n$.

Here are details removing any small-support hypothesis on $v$.
Translate the entire continuum expectation to arrange faces of
an allowed tiling as in jetlimits §2. Keep a fixed small open
range of offsets in each direction. Spatially these still
put the repeated boxes well inside one cell. In time use
offsets smaller than half the interior margin of a slab
and also half the margins of the finitely many endpoint
lists representing $v$. This keeps exactly $m$ intervals'
insertions per interior cell and puts endpoint occurrences
outside these time cells. The endpoint positions now have
only finitely many forbidden residues per coordinate modulo
$\ell$, independent of $n$, since $2n\tau'$ is an integral
multiple of $\ell$. In each joint endpoint test use a finite
smooth partition into product boxes so that for each pair of
restricted endpoint lists an offset from those ranges avoids
all faces by a positive margin. Such boxes exist by first
avoiding the finitely many forbidden values at each point,
then using compactness. They can be chosen to work for both
reflections. Expand the endpoint tests on these boxes by
Fourier series with cutoffs. Their orders and constants may
depend on $v$.

For a tensor term and fixed $n$ use the multiple-cell bound
of jetlimits §§2–3 before increasing the period. Each occupied
cell pays its **own** filled estimate after the chessboard
root. Thus endpoint constants need no control by the interior
list. The repeated cells have at most two fixed patterns up
to translation, with uniform interior margins on the whole
offset range. Use one group in each such cell. In applying
this to the corrected continuum law expand jetlimits (5)
inside the cells first, at fixed $n$. The removed terms
are supported on common diagonals, so none crosses a cell
face. The same is true of the finite substitutions of
covariant. Their bounds have the same uniformity by grid
translation, compact offset bounds and finite order. For
each endpoint, the sums over its finitely many occupied
cells and Fourier coefficients give a constant independent
of $n$. Interior terms give one fixed constant per cell
and one finite order per profile occurrence. This proves
(3) after the two limits. The continuous shift to arrange
the faces applies to the corrected continuum expression only.

Pass to $n\to\infty$ for boundedness independent of $v$.
Joint smooth tests in $p$ positions follow by absolute
operator-norm Fourier summation with order $(r_0+4)p+2$.
Distributional continuity of the forms identifies the
operator on the core. Use motion (2) for the general list
and its completions. Thus the adjoint identity holds
everywhere. For $u$ strictly below both margins,
\[
        A_\tau(E)=e^{-uH}
              A_{\tau-2u}(T_{-u e_4}E)e^{-uH}.
\]
Any fixed powers of $1+H$ are allowed on the two ends.
Taking the input vacuum in (2) and $\tau$ above the last
position gives every compact positive class. Thus these
operators act cyclically. The real-time point-field
construction is a further step.

## 3. Projection on invariants

For compact polynomial words $W,A$ let $E_0=\mathbf1_{\{0\}}(H)$.
There is a bilinear form $L$ invariant under independent
translations of either input such that for $r=|x|$ large,
\[
 \begin{split}
 |\omega(W T_x A)-L(W,A)|&\le C_{W,A}
  \begin{cases} r^{-2}&\text{both even},\\
                r^{-3}\log r&\text{both odd},\end{cases}\\
 L(\vartheta W,A)&=\langle[W],E_0[A]\rangle
                                  \quad(W,A\text{ positive}).
 \end{split}                                                       \tag{4}
\]
Opposite parities give zero. To prove this, repeat quadrants
§3 with the projection $P_a$ replaced by identity. Its
only hypotheses were the cone in each coordinate direction,
the common value on overlaps of the tubes on real points,
signed reflection relations and finite positive shifted
norms. These hold by fullcone §1, the fact that each full
pairing is the same expectation, and the signed symmetry
on the completed lists. For clarity the odd half difference
on opposite radii has nonnegative Laplacian and satisfies
$m''+3m'/r-3m/r^2\ge-Cr^{-5}$. The even sum after character
decomposition satisfies $(r^3 S')'\ge-Cr^{-3}$ when all
signs agree, with mixed signs already giving $O(r^{-2})$.
The comparison functions and integrations there yield the
two norm bounds of quadrants (3) for the full space.

Choose an oriented coordinate $a$ with $x\cdot a\ge r/2$
and put the plane midway in this coordinate. Multiply the
two norm bounds on the complement of the invariants. The
invariant part is independent of the normal separation
and transverse shift by the cone. For odd words it vanishes.
Compare perpendicular choices at large equal displacements
on their sum, opposite choices through a third direction.
This gives one $L$, with independent shifts absorbed into
the displacement. These estimates apply also to separated
joint groups by motion §4 after evaluating each group.

## 4. Lorentz invariants

Carry the form to every normal $a$. Equation (4) gives
$L(\vartheta_a B,B)\ge0$ for every list by first translating
it to the positive side. If this number vanishes, the
projected vector vanishes, so $L(W,B)=0$ for every $W$
by the independent translation law. For even $A$ and
perpendicular $a,b$ set $B=A-\vartheta_a\vartheta_b A$.
The reflections commute and square to one on even lists
by conjugating the coordinate pair, hence
$\vartheta_a B=-\vartheta_b B$. The two nonnegative numbers
are opposites and vanish. Thus the second argument of $L$
is invariant under these half turns. Their products give
every lifted rotation on even inputs, since a rotation in
any two-plane is the product of half turns about planes
spanned by one fixed perpendicular and two lines making
half the angle in that two-plane. The spin sign is trivial
there. Odd inputs have zero projection. Consequently
$E_0[R_t A]=E_0[A]$ for all small real angles on positive
words. By lorentz (3) and its strip continuation this holds
for boosts, hence by density and adjoints $U(g)E_0=E_0$.
Each closed charge and adjoint vanishes on this range by
fullcone §2. Neither uniqueness of the invariant vector
nor a strict gap above it has been used.
