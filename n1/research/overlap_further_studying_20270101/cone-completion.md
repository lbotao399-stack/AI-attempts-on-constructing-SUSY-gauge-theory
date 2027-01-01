# A supersymmetric numerator for the entire current multiplet on the light cone

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Use the original massless AP
construction and the pre-threshold hypotheses of
[Radial subtraction](radial-subtraction.md). On the physical
quotient use [Algebra, (3)–(5), (13)–(18), (32)–(33)](../overlap_adjoint_20261205/overlap_supercharge_algebra_dec25.md)
and the full physical vacuum charge relations of
[Operators, Theorem 4](../overlap_adjoint_20261205/overlap_schedule_operators_dec26.md).
In particular $a,r,\bar r$ in those conventions are nonzero.
We keep the old-to-full field and charge identification.

**Result.** On the multiplet
\[
       \mathfrak M=(\varphi,\bar\varphi,\Lambda,\bar\Lambda,
                   F,\bar F,R,J,\bar J,\Theta)
\]
there is a two-point kernel $H$ as in Radial subtraction
for all four rigid charge identities, both supercurrent
divergences, the symmetric stress divergence and the algebraic
trace relations. No absence of massless states in $R,J,\Theta$
is required. This is an auxiliary polynomial calculation for
the physical spectral restriction. It adds no source or
field to the theory.

## 1. What can occur at nonzero null momentum?

Work in the joint spectral resolution away from its vertex.
One can first multiply by smooth spectral cutoffs on compact
patches. The charges preserve this resolution and are bounded
there by the mixed bracket and positivity. The vacuum-to-field
measures of the finite multiplet can be represented by Gram
vectors in those fibers, by polarizing their two-point
measures. The identities on smears give identities between
these vectors almost everywhere. Equivalently take the
finite Gram matrices with densities against the sum of
their positive diagonal measures. The null space is respected
by the charge matrices by the same norm bound. Derivatives
multiply by the continued symbol $d$ on the field, with
$d^2=0$ on this shell.

First, $\varphi,\bar\varphi$ and all their descendants
have zero vectors here. We recall the mechanism from
[the anomaly argument §§1–4](../overlap_adjoint_20261205/overlap_np_anomaly_excludes_chiral_lightcone_dec26.md).
At a nonzero null momentum the Hermitian matrix of mixed
brackets has rank one. In spin frames at that momentum the
derivative matrix $d_{\beta\dot\beta}$ has only the $11$
entry and the second undotted charge is zero, by positivity
of its anticommutator with its adjoint. Yet (33) gives
\[
        q_2 J_{1\dot1\,1}=(2ra/3)\epsilon_{21}d_{1\dot1}\bar\varphi .
\]
Use the reflected equation too, then spectral commutation.
A change of spin frames on a patch is just a linear
combination of the matrix identities there. This argument
does not restrict the traceless part of the stress by itself.

Second, the vector field $R$ has shell vector of the form
\[
                             R_\mu=d_\mu u .
\]
Here and below write field names also for their one-field
vectors. To see this, its positive two-point measure in real
Lorentz components on this orbit has density
$c\,g_{\mu\nu}+b\,k_\mu k_\nu$ relative to the invariant
measure $d^3\mathbf k/(2|\mathbf k|)$, with $g$ the Minkowski
metric. Use the adjoint in the first component, undoing
the constant Euclidean component conversion. For detail,
a covariant tensor measure on the orbit has smooth density:
average its transform with a smooth compactly supported
function on the Lorentz group of integral one. This gives
the measure back by covariance. The action map to the
orbit is a submersion, so integration in local product
coordinates gives a smooth kernel, with compact input
region for compact output. At one null ray choose
$k,n,e_1,e_2$ with $k\cdot n=1$, $n^2=0$ and orthonormal
spacelike transverse vectors. Transverse rotations allow
$kk,kn,nk,nn$, the transverse metric and area form.
Invariance under $e_i\mapsto e_i+s_i k$,
$n\mapsto n+\sum s_i e_i+|s|^2 k/2$ kills $nn$ and the
area form and fixes the two mixed coefficients to the same
value opposite to the transverse metric coefficient in the
Euclidean transverse basis. This leaves precisely the two
tensors displayed above. The positive form has zero quadratic
value on $k$, so its whole row against $k$ vanishes. This
forces $c=0$. The Gram vectors are therefore longitudinal.
One recovers $u$ by division by any nonzero component of
$d$ on a patch. It transforms as a scalar.

In the same spin frames, put $q=q_1,\ \bar q=\bar q_{\dot1}$.
On $u$ define
\[
          A=\frac{\bar q q}{a d_{1\dot1}}u,\qquad
          B=\frac{q\bar q}{a d_{1\dot1}}u .                         \tag{1}
\]
These are complementary projections by (32). In arbitrary
frames $\bar q_{\dot\beta}q_\alpha u=a d_{\alpha\dot\beta}A$
and $q_\alpha\bar q_{\dot\beta}u=a d_{\alpha\dot\beta}B$,
since the other charge directions are zero. Thus $A,B$ are
scalar and patch independent. They satisfy
$\bar q_{\dot\alpha} A=q_\alpha B=0$.
Write $\psi_\alpha=q_\alpha A$ and
$\bar\psi_{\dot\alpha}=\bar q_{\dot\alpha}B$.
By (17) we now have
\[
 J_{\mu\alpha}=d_\mu\psi_\alpha,\quad
 \bar J_{\mu\dot\alpha}=-d_\mu\bar\psi_{\dot\alpha},\quad
 \Theta_{\mu\nu}=\tfrac12 d_\mu d_\nu(A-B) .
\]
For the last identity use $\mathcal C^3=0$ and
$\mathcal C^1_{\mu\nu}=d_\mu d_\nu(A+B)$ here.

Take bilinear two-point functions in one order, including
the continued adjoint conversion in the first leg as needed.
The only scalar coefficients to specify are those for
$A,B$ and $B,A$, each a constant relative to the scalar
shell measure, by covariance. Indeed $A,A$ vanishes by
moving the outer barred charge in (1) onto the other $A$,
and likewise $B,B$. This uses the graded vacuum Ward identity
with opposite derivative symbols on the two legs. Supersymmetry
fixes all fermion pairings by the same move. The use of
(1) on a spectral patch can be made on either leg since
the shell restriction of the Ward identities is an equality
of measures. We need no choice of a vacuum sector.

## 2. A polynomial continuation that preserves the equations

Off the cone use $d_{\alpha\dot\alpha}=t^\mu_{\alpha\dot\alpha}d_\mu$
as in Algebra. Put $D=\sum_\mu d_\mu^2$, so
$\det(d_{\alpha\dot\alpha})=-D$ in frames with
$\epsilon_{12}=\epsilon_{\dot1\dot2}=1$. Introduce formal
letters $(A,\psi,f)$ and $(B,\bar\psi,\bar f)$ with
\[
 \begin{split}
 q_\alpha A&=\psi_\alpha,&
 q_\alpha\psi_\beta&=\epsilon_{\alpha\beta}f,&
 \bar q_{\dot\alpha}\psi_\beta&=a d_{\beta\dot\alpha} A,&
 \bar q_{\dot\alpha} f&=a(\slashed d\psi)_{\dot\alpha}.
 \end{split}                                                        \tag{2}
\]
Here $\bar q A=q f=0$. Interchange dots and undots for
the second triple, using Algebra (4) for both slashes.
These are ordinary finite polynomial matrices satisfying
the mixed and pure brackets. The extra top letters will
contribute only contact terms or factors vanishing on
the shell.

With $d$ on the first slot and $-d$ on the second, use
the following nonzero entries of a bilinear numerator from
the first triple to the second:
\[
       (A,B)=1,\quad
       (\psi_\alpha,\bar\psi_{\dot\beta})=a d_{\alpha\dot\beta},
       \qquad (f,\bar f)=a^2 D .                                     \tag{3}
\]
Use a separate copy with the roles and dots interchanged
for the other order. Same-triple entries are zero. The
pairing is rigid invariant. For instance the first odd
entry follows by acting on $A,\bar\psi$, with $-d$ on the
second slot. Acting on $\psi_\beta,\bar f$ gives
$\epsilon_{\alpha\beta} a^2 D$ plus
$a^2\epsilon_{\alpha\beta}\det d$, which cancel.
The barred checks on $\psi,B$ and $f,\bar\psi$ give
the same two identities. All remaining terms vanish
by parity, chirality or the zero entries in (3).

Use the following map of multiplet components into these
letters, with the symbol on the corresponding leg:
\[
 \begin{aligned}
 R_\mu&=d_\mu(A+B),&
 \Theta_{\mu\nu}&=\tfrac12(d_\mu d_\nu-\delta_{\mu\nu}D)(A-B),\\
 \bar\varphi&=\tfrac{3}{2ra} f,&
 \varphi&=-\tfrac{3}{2\bar r a}\bar f,\\
 \bar\Lambda&=\tfrac{3}{2r}\slashed d\psi,&
 \Lambda&=-\tfrac{3}{2\bar r}\slashed d\bar\psi,\\
 \bar F&=\tfrac{3a}{r}D A,&
 F&=-\tfrac{3a}{\bar r}D B,\\
 J_{\beta\dot\beta\alpha}
   &=d_{\beta\dot\beta}\psi_\alpha+
                2\epsilon_{\alpha\beta}(\slashed d\psi)_{\dot\beta},&
 \bar J_{\beta\dot\beta\dot\alpha}
   &=-d_{\beta\dot\beta}\bar\psi_{\dot\alpha}-
             2\epsilon_{\dot\alpha\dot\beta}(\slashed d\bar\psi)_\beta .
 \end{aligned}                                                       \tag{4}
\]

## 3. Checks and normalization

For the spinor trace the antisymmetric part of
$d_{\beta\dot\beta}\psi_\alpha$ in $\alpha,\beta$
is $-\epsilon_{\alpha\beta}(\slashed d\psi)_{\dot\beta}/2$.
Thus (4) has exactly the two trace coefficients of (17).
The divergence of $J$ is zero. Indeed contraction of
$\epsilon_{\alpha\beta}(\slashed d\psi)_{\dot\beta}$ with
$d_\mu$ on the vector slot gives $-D\psi_\alpha/2$ by
(3)–(4) of Algebra. The barred calculation includes the
overall minus. The stress is symmetric and transverse.
Its trace is $-3D(A-B)/2$ while $\partial\cdot R=D(A+B)$,
which gives both equations (18).

Acting with $q$ on $R$ now gives (17) immediately. Acting
with $\bar q$ on $J$ gives $a(d_\mu d_\nu-\delta_{\mu\nu}D)A$
in vector notation. This uses
$\bar q_{\dot\alpha}(\slashed d\psi)_{\dot\beta}
=a\epsilon_{\dot\alpha\dot\beta}D A$. The right side
of (17) agrees since $\mathcal C^3=0$ and
$\mathcal C^1=(d d-\delta D)(A+B)$. The opposite calculation
gives $-a(d d-\delta D)B$. Applying $q_\gamma$ to $J$ gives
\[
   (\epsilon_{\gamma\alpha}d_{\beta\dot\beta}
        +2\epsilon_{\alpha\beta}d_{\gamma\dot\beta}) f
     =(\epsilon_{\alpha\beta}d_{\gamma\dot\beta}
        +\epsilon_{\gamma\beta}d_{\alpha\dot\beta}) f
\]
as required by (33). Interchanging the spin types gives the
opposite sign for the barred current. For $\varphi$ and
its reflected partner the entries in (4) are precisely their
successive variations in (2), including the factor $1/2$
on $F$ in (16). The remaining action on them follows from
the mixed bracket.

For the variation of stress use the following equivalent
singleton representative in the physical quotient. Extract
$\Theta$ from the mixed equation for $\bar q J$ of (17),
then apply $q$ by replacing $q_\gamma\bar q_{\dot\beta}J$
with $a d_{\gamma\dot\beta}J-\bar q_{\dot\beta}q_\gamma J$
and varying the improvements. Symmetrize the two stress
indices. Use the other mixed equation for its reflected
variation. This involves only derivatives of components
of the multiplet. It agrees with the physical class by
(17), (32)–(33), and works identically on (4) by (2)
and the preceding mixed check. No comparison of an
off-shell stress representative modulo the physical equations
is used.

Apply (3) to (4) on both legs and divide by $|p|^2$ with
$d=\mathrm i p$. Multiply the two ordered pieces by their
scalar coefficients from §1 in units where $1/|p|^2$ has
the time kernel of Radial subtraction §2. This gives $H$.
On the light cone the slash in either spin pairing vanishes
by the determinant identity, as do all terms containing
a top letter paired with anything. Consequently the
numerators there reduce precisely to the one-field formulas
of §1 and their Ward pairings. In particular the arbitrary
scalar measures in the massive spectrum never enter this
choice. All polynomial Ward and conservation equations
hold for the numerator **before** division. Terms with
$D$ in (3)–(4) cannot be dropped before making these checks.

One may use the two ordered coefficients first and impose
the actual graded exchange and reflection symmetries on
the joint local solution by averaging. The auxiliary
continuation needs neither a positive realization as new
fields nor any assertion that $R$ has a nonzero massless
residue. The construction controls the current multiplet
only. A different high operator can have independent
matrix elements at null momentum.
