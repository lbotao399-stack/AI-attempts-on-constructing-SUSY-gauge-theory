# Four coupled Ward equations on the full space of local fields

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Work with the physical hypotheses of
[Index response](index-response.md), [Wilson field](wilson-field.md)
and [Charge scales](charge-scales.md) on the same selected theory.
Use zero energy and the common finite-dimensional quotient by
physical null fields. No value, or sign, of $\xi$ is assumed.

We give an inverse formula for **all four** physical charges before
any cancellation of free pairs. It uses the original exterior
index density and the two Wilson insertions of opposite chiralities
on the annulus. It needs neither a trace spinor on the annulus nor
a charge matrix on any of the high input fields. The data include
ordinary correlations with variations of **low exterior** fields.
In particular this is a change of observables, with a stability
bound and a separate unshifted version. It does not evaluate the
integrals in those observables.

## 1. Fields, sources and probes

Use the unreflected spin names of
[Algebra (13)–(18)](../overlap_adjoint_20261205/overlap_supercharge_algebra_dec25.md).
Write $Q_i$ for the four charges and let $\sigma_i=+1$ for a dotted
charge, $-1$ for an undotted charge. Use axial charge $+1$ on the
positive gluino and $-1$ on the negative one. A free charge $Q_i$
changes it by $\sigma_i$. The physical change is the same modulo
four. Let $j$ insert a field in thin coordinates with a smooth
input profile inside a plateau, and normalize
\[
        d_i=\gamma_i I_l^{-1}Q_i I_l,\qquad
        |\gamma_i|=M^{-1/2},\qquad M=a_0/a_l,\quad a_0=1.
\]
Keep the phases and the current normalization of
[Symmetry](../overlap_adjoint_20261205/overlap_schedule_symmetry_dec26.md).
The number is handled separately, $Q_i1=0$, and the image of a
centered field has zero mean by the vacuum Ward identity. Fix all
inputs through dimension $A$ and take **one common target**
through $A+1/2$ on centered fields. Use orthonormal coordinates
of the free complements split by axial charge. In the physical
quotient only the residue modulo four has to be preserved by
these coordinates.

The map $P$ reads the target by separated exterior tests, with
$Pj=1$ on that target. More precisely, use the indicated input
profile in each row for every field, and apply the inverse of
the ordinary square matrix after forming the column of readings.
Use the profiles and exterior words at scale $1/M$ of
[Axial inversion §2](axial-inversion.md). Put $U=jv$ for a
source basis vector $v$ of parity $p$ and free axial charge $m$.
All equations for $v$ are linear in that coordinate. In
formulas where the exterior $O$ is displayed explicitly, $P$
applied to an expectation means this inverse on the row vector
of expectations arranged as a column. Exterior supports are
beyond the shell, in the opposite half-space used for separation.

Let $\chi_l$ be the plateau of Axial inversion. Set
$\mathcal A_i=\sigma_i R_\mu(\partial_\mu\chi_l)$,
$\mathcal J_i$ equal to the corresponding normalized current
flux without $\gamma_i$, and
$\mathcal K_i=\mathcal J_i+(Q_i(\sigma_i R_\mu))(\partial_\mu\chi_l)$.
The variation inside the parentheses acts on a single field.
Define even annular insertions $D_{ih}$ by
\[
                \mathcal K_i=\sum_h Q_h D_{ih}.                     \tag{1}
\]
Here is the precise choice. Use the vector-to-spin conversion
of Algebra on the derivative test, writing its dual components
as $g^{\beta\dot\beta}$ so that contraction with a vector $V$
gives $\sum V_{\beta\dot\beta}(g^{\beta\dot\beta})$. For
$i=\dot\alpha$ use
\[
  D_{\dot\alpha,\beta}=\frac{4\bar r}{3}
     \sum_{\dot\beta}\epsilon_{\dot\alpha\dot\beta}
                                  \varphi(g^{\beta\dot\beta}).
\]
For $i=\alpha$ use
\[
  D_{\alpha,\dot\beta}=\frac{4r}{3}
     \sum_{\beta}\epsilon_{\alpha\beta}
                             \bar\varphi(g^{\beta\dot\beta}).
\]
The other entries vanish. In particular **both** formulas have
a plus sign, since the undotted row uses $-R$. Equation (1)
follows from Algebra (17), $\Lambda_\beta=Q_\beta\varphi$ and
$\bar\Lambda_{\dot\beta}=Q_{\dot\beta}\bar\varphi$.

The numbers $r,\bar r$ are in the low multiplet normalization.
They may be taken from low readings. Indeed the antisymmetric
parts of $Q_\alpha R_{\beta\dot\beta}$ and
$Q_{\dot\alpha}R_{\beta\dot\beta}$ are respectively
$-r\,\epsilon_{\alpha\beta}\bar\Lambda_{\dot\beta}/3$
and $\bar r\,\epsilon_{\dot\alpha\dot\beta}\Lambda_\beta/3$.
Take any separating row nonzero on the indicated spinor and
solve that one scalar equation. The spinors are nonzero since
the mixed brackets translate the two nonconstant masses.

## 2. All entries from the same four equations

On the target put
\[
 F_i=P\mathcal A_i j,\qquad
 B_{ih}=(\gamma_i/\gamma_h)\,P D_{ih} j.
\]
For arbitrary real $\tau_i$ define the measured vector
\[
 y_i=(-1)^{p+1}\gamma_i P\left[
       \sum_h\omega\big(D_{ih} U (Q_h O)\big)
            -\omega\big((\mathcal A_i-\tau_i)U (Q_i O)\big)
                         \right].                                 \tag{2}
\]
Use the graded product rule with the original order inside
each $Q_i O$. The same ordinary inverse acts on both terms.
The exact physical identity is
\[
 \boxed{\qquad ((1+\tau_i)1-F_i)d_i v+
                   \sum_h B_{ih}\,d_h v=y_i .\qquad}                \tag{3}
\]
To prove it, move $Q_h$ in (1) off the annular mass. The
variation on $U$ contributes $-B_{ih}d_hv$ in the reading
of $\gamma_i\mathcal K_i U$ and that on $O$ contributes
the first term of (2). In the second term use the vacuum
identity on $(\mathcal A_i-\tau_i)U O$. Varying the shell
gives $(\mathcal K_i-\mathcal J_i)U$, and varying $U$
gives $(F_i-\tau_i)d_i v$ after reading. The current term
has matrix $d_i v$ by the plateau identity. Subtraction
gives (3). The exterior variation is needed on the entire
word even when the projection of part of the word is zero.

Let $\Pi_i$ be the coordinate projection onto targets of
axial charge $m+\sigma_i\bmod4$ and the required parity.
Project row $i$ and restrict unknown $h$ to $\Pi_h$.
Write $\mathcal L$ for this square block operator,
$\Pi y$ for the projected right side. Take
\[
       \tau_i=\sigma_i m+2,\qquad
       \eta=\max_i\|F_i-\sigma_i F^0\|,\qquad
       b=\|(\Pi_i B_{ih}\Pi_h)_{ih}\|.
\]
Here $F^0$ is the diagonal free axial charge. Then for every
sufficiently late level at this fixed cut,
\[
 \begin{split}
       (d_i v)_i &=\mathcal L^{-1}\Pi y,\\
       \|\mathcal L^{-1}\|&\le (2-\eta-b)^{-1},\qquad
       \eta=o(1),\qquad b=O(1/\log M).                             \tag{4}
 \end{split}
\]
Indeed on a row of free charge $m+\sigma_i+4j$ the
unperturbed multiplier is $2-4\sigma_i j$. Its absolute
value is at least two for every integer $j$. The remaining
norm bounds are proved below. The projection need not
commute with the unprojected shell matrices for this
argument. Empty rows and columns are omitted together.

The shift by two brings an ordinary exterior correlation
into (2). With $\tau_i=\sigma_i m$ and the $j=0$ coordinates
given separately, subtract their **full** columns in (3)
and project away their rows. The same proof gives denominator
$4-\eta-b$ for the remaining unknowns. These labels are
axial differences before free cancellation. A nonzero $j$
does not by itself identify a physical instanton pair.

## 3. Size of the chiral coupling and the microscopic readings

We claim, for either fixed mass in Algebra,
\[
                  \|M I_l^{-1}\varphi\|
                 +\|M I_l^{-1}\bar\varphi\|
                             =O(1/\log M).                         \tag{5}
\]
Use the two dimension-three thin coordinates, with no lower
charged coordinate. Take a smooth unit-integral nonnegative
bump in shape space separated from its reflection, with
**no** factor $M^4$ on the scaled profile. In these thin
coordinates the reflected Gram matrix is bounded below by a
positive constant for all large $l$ by free comparison on
the two scalar fields. Equivalently use the two opposed
free mass tests in [Matching §2](../overlap_adjoint_20261205/overlap_current_comparison_matching_dec26.md).
The squared norm of the same profile with either of the
fixed masses is $O(M^{-2}/\log^2 M)$ by
[Bare calibration (3)](bare-calibration.md) and Algebra,
Lemma 2. This uses only a bound on the two-point form, not
a lower bound on the equal-sign coefficient. Comparing norms
proves (5). The factor $M$ on the derivative of the plateau
is exactly the one in (5).

First choose free separating rows as in Axial inversion §2.
With these rows every additional bounded thin insertion on
the annulus has bounded readings by the joint short-distance
comparison on fixed separated shapes. Thus (5) gives the
bound on $b$, since the ratios of the $\gamma$ have modulus
one. With the **same** ordinary inverse, the axial flux
comparison of Axial inversion (4) gives $\eta=o(1)$.

For the final choice of exterior use words in the current
multiplet. By [Generation §9, Corollary 2](../overlap_adjoint_20261205/overlap_schedule_generation_dec26.md)
these span a dense subspace of the physical half-space,
including the six bilinears and conserved currents. Use a
separating plane beyond the annulus. At fixed $l$, approximate
the finitely many original exterior vectors on its far side
so that every ordinary, axial and mass pairing used for
$F_i,B_{ih}$ changes by at most $M^{-1}$. This follows by
Cauchy–Schwarz with the finite norms of all the interior
vectors, now including the ones containing a shell. Parity
can be retained by projection. The ordinary inverse stays
bounded and both estimates survive. This does not impose a
bound on the length of the approximating words. For (2)
use the **actual** variations of these new exterior words
from Algebra (13)–(17),(33). No convergence of variations
of the approximations is needed. The low multiplet choice
avoids asking for a Ward table for arbitrary low tensor
components.

The inputs of (2)–(4) can now be read before cancellations
with the same AP prescription at each fixed $l$.

* In every axial reading replace $\mathcal A_i-\tau_i$
  by the full operation (4) of Index response on the
  test word, using $\sigma_i$ and subtracting $\tau_i$.
  For $F_i$ use zero subtraction. This uses the actual
  exterior profile of the overlap index and the axial
  derivation on all the centered letters in the word.
  It applies to each term of the varied exterior, including
  scalar subtractions. Its equivalence to the compact
  profile is exact before taking a limit.
* For $D_{ih}$ use the Wilson derivative (1) of Wilson
  field, reflected for $\varphi$ and unreflected for
  $\bar\varphi$, with $u=1,v=0$. Multiply the ultraviolet
  field by $\mathcal C_{\rm old}/\sqrt3$ to obtain the mass
  of Algebra. The limitation to a separated shell is important
  here. This use of the field comparison occurs **after**
  moving $Q_h$ in (1) onto both other factors. It requires
  no bare supersymmetry variation of the Wilson polynomial.
* The remaining fields and the ordinary inverse use their
  original physical stencils. Use the same fixed low
  normalizations in every row. The terms with subtractions
  are taken as a whole in the ordered limits. The procedure
  uses the four-AP vacuum and includes every saturation.

By (4) the inverses exist also on sufficiently late measured
matrices in these iterated limits. On any fixed cut the operator
recovered is the actual one by uniqueness in (3). Thus after
undoing the changes of coordinates and phases, its restrictions
agree when the cut increases and its brackets are the normalized
physical ones, using the corresponding larger target cuts for
compositions. These assertions rely on the physical domain and
Ward hypotheses. They do not prove those hypotheses from the
finite calculation.

## 4. Resolution of a specified instanton order

Write $\mathcal L=D+B$ with $D$ the four measured diagonal
blocks, including the full axial matrices, and $B$ the projected
mass blocks between opposite chiralities. Let $a_*=2$ for the
full system, $4$ for the restricted system. At a late fixed
level put $\rho=b/(a_*-\eta)<1$. Then
\[
  Z_n=\sum_{j=0}^{n-1}(-D^{-1}B)^j D^{-1}\Pi y,\qquad
  \|Z_n-(d_i v)_i\|\le \rho^n\|(d_i v)_i\| .                      \tag{6}
\]
Use the modified right side in the restricted case. This
is a telescoping identity with the exact solution on the
right. No upper bound on an individual varied exterior
measurement is required. The full normalized physical
matrices are bounded at late levels by the free comparison
or at most $M^{o(1)}$ by [Charge scales (2)](charge-scales.md)
and the filtration bound $w\mapsto w+1/2$.

Fix an order $s\ge1$ and a precision margin $\delta>0$.
Taking
\[
          n=\left\lceil(6s+2\delta)
                         \frac{\log M}{\log\log M}\right\rceil
\]
gives an error at most $M^{-6s-2\delta+o(1)}$ from the
iteration by (4). This is small enough for the rank
difference in Charge scales §4 with offsets
$\pm\delta$ for $0<\delta<3$. Use the same estimate on
the preceding input cut. All products of matrices here
reuse the same finite set of limiting correlations. No
higher-point limit is taken at a word length growing with
the iteration count.

For actual measured data let $\|\widehat{\mathcal L}-\mathcal L\|
\le e_L$ and $\|\widehat y-\Pi y\|\le e_y$, after projection.
For any proposed tuple $Z$,
\[
 \|Z-(d_i v)_i\|\le
 \frac{\|\widehat{\mathcal L}Z-\widehat y\|+e_L\|Z\|+e_y}
 {\sigma_{\min}(\widehat{\mathcal L})-e_L}                         \tag{7}
\]
when the denominator is positive. In particular (6) alone
does not supply the precision of the microscopic readings,
the onset of the rank test, or the ranks of the unknown
arrows. Those remain separate from the inversion.

[Tests](test_np_four_charges.py) check the signs with both
input parities, resonant and nonresonant projections, the
failure of commuting a projection with a shell, and the
iteration with noncommuting blocks.
