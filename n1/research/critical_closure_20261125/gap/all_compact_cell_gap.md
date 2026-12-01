# A stronger first Wilson lift on every compact gauge field

25 November 2026. Human operator: Li Botao. Author: ChatGPT, GPT-6
Astra Pro, coordinating agent. Task: [Issue 69](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/69).
Input: `a573a6a4aab8412655530317e6e4fae2dac7e617`.

The notation and physical normalization are exactly those of
[the original fine-gap proof](../../stage30_20261124/wilson/fine/gap_and_locality.md):
`D_W` is the canonical Wilson matrix, `m` its dimensionless bare mass,
`Q` the complete increasing-coordinate forest average with coefficient
`1/9`, `L=D_W+Q^dagger Q`, and `G=L^(-1)`. No physical field, source,
or action is changed. The only matrix scaling below is an integer
scaling used to certify a finite quadratic inequality.

## 1. Result and scope

For every compact SU(2) gauge field on every compatible periodic cell
lattice, with the original antiperiodic fermion-time seam,

\[
 \boxed{\operatorname{Re}(D_W(m)+Q^\dagger Q)
                     \ge (m+1/108)\mathbf1.}                 \tag{1}
\]

In particular,

\[
 \boxed{|m|\le1/216\quad\Longrightarrow\quad
      \|G\|,\ \|G^\dagger\|\le216.}                         \tag{2}
\]

This improves the earlier `1/1296` massless lifted gap to `1/108` and
its symmetric signed interval from `|m|<=1/2592` to `|m|<=1/216`.
The result is about the actual **lifted** fluctuation matrix. It supplies
no lower bound on the unlifted physical Dirac spectrum. Later blocked
interactions, their source radii, and the tuned mass remain separate.

## 2. The exact cell quadratic form

The original Wilson identity is

\[
 \operatorname{Re}\langle\psi,D_W(m)\psi\rangle
 =m\|\psi\|^2+\frac12\sum_\mu\|(T_\mu-\mathbf1)\psi\|^2.
                                                               \tag{3}
\]

Keep only the eighty forest edges in each `3^4` cell in the positive
sum. Gauge-transform all cell spinors to their root along those same
paths. This is a unitary change on all twelve spin/color components
at each site. Every retained edge transport becomes the identity and
the original `Q` becomes the ordinary sum divided by nine. The exact
remaining form in one cell is

\[
 \frac12\sum_{\text{eighty forest edges }\{x,y\}}
                         \|\psi(x)-\psi(y)\|^2
       +\frac1{81}\left\|\sum_{x\in\{0,1,2\}^4}\psi(x)\right\|^2.
                                                               \tag{4}
\]

All discarded edges are positive terms of (3), including edges
crossing cell boundaries and the temporal seam. Curvature and global
holonomy therefore impose no restriction on this argument.

The tree in (4) is the union of the actual increasing-coordinate paths.
For every nonroot site its parent decreases its last nonzero coordinate
by one. Thus its eighty edges and all eighty-one sites are fixed by
the source block; no optimized replacement tree is introduced.

It suffices to prove that the scalar `81` by `81` matrix of (4) has
eigenvalues strictly above `1/108`. The same inequality then tensors
with the complete twelve-dimensional spin/color identity.

## 3. An exact rational inertia certificate

Subtract `1/108` from one half of the ordinary tree Laplacian and
multiply by `108`. The resulting integer matrix has diagonal entry
`54 degree(x)-1`, entry `-54` on each tree edge, and zero otherwise.
Its row sums are exactly `-1`, so the constant vector is an exact
eigenvector with eigenvalue `-1`.

Eliminate sites in descending lexicographic order, leaving the root
last. Every eliminated site has only its parent remaining. Its diagonal
pivot is its initial diagonal minus `2916` divided by each already
eliminated child pivot. The update of its parent is exactly

\[
 \text{new parent diagonal}
 =\text{old parent diagonal}-\frac{2916}{\text{child pivot}}.
                                                               \tag{5}
\]

Completing the square uses

\[
 (\text{child pivot})
 \left|\psi(x)-\frac{54}{\text{child pivot}}\psi(\text{parent})\right|^2.
                                                               \tag{6}
\]

This is an invertible triangular congruence whenever the displayed
pivots are nonzero. There are only nine distinct pivots. The following
brackets are rational, not floating-point estimates; both endpoints
in the last column are divided by one hundred.

| Last nonzero direction | Its coordinate | Multiplicity | Certified pivot bracket, divided by 100 |
|---:|---:|---:|---:|
| 3 | 2 | 27 | `[5300, 5300]` |
| 3 | 1 | 27 | `[5198, 5199]` |
| 2 | 2 | 9 | `[5090, 5091]` |
| 2 | 1 | 9 | `[4761, 4762]` |
| 1 | 2 | 3 | `[4366, 4367]` |
| 1 | 1 | 3 | `[3088, 3089]` |
| 0 | 2 | 1 | `[323, 324]` |
| 0 | 1 | 1 | `[-84318, -84317]` |
| root | — | 1 | `[669, 670]` |

For example, the first three pivots are exactly

\[
 53,\qquad 107-\frac{2916}{53}=\frac{2755}{53},\qquad
 107-\frac{2916}{2755/53}=\frac{140237}{2755}.              \tag{7}
\]

For a site whose last nonzero direction is `mu`, its children consist
of the sites obtained by increasing a later direction from zero to one,
and, when its coordinate equals one, the site increasing that coordinate
to two. Its degree is `4-mu` for coordinate two and `5-mu` for coordinate
one. These facts and (5) uniquely specify every subsequent rational
entry of the table. The root starts with diagonal `215` and has the
four coordinate-one children. The
[certificate](all_compact_gap_certificate.json) contains every exact
numerator and denominator.

The congruence has eighty positive pivots and one negative pivot.
The constant eigenvector already accounts for that unique negative
direction. Hence one half of the tree Laplacian is strictly larger
than `1/108` on the orthogonal complement of the constants. The last
term in (4) is exactly the orthogonal projection onto constants; it
has eigenvalue one there and zero on the complement. Thus (4) is
strictly larger than `1/108` times the complete cell squared norm.

Summing the disjoint cells in (3) proves (1). For every finite spinor,

\[
 (m+1/108)\|\psi\|^2
 \le\operatorname{Re}\langle\psi,L\psi\rangle
 \le\|\psi\|\,\|L\psi\|.
                                                               \tag{8}
\]

The adjoint has the same Hermitian part. For `m>-1/108` both matrices
are invertible and their inverse norms are at most `(m+1/108)^(-1)`.
Equation (2) follows from `1/108-1/216=1/216`.

## 4. Explicit all-compact locality

Let `d(x,y)` be the shortest periodic lattice distance in the existing
`l1` metric, and conjugate by multiplication by
`exp[d(x,y)/13824]` for a fixed site `y`. Each Wilson hopping has norm
one, there are eight of them per row and per column, and its endpoints
are at distance one. The scalar/color block row and column sum of
`Q^dagger Q` is one, and its endpoints are at distance at most eight.
The conjugated operator minus `L` therefore has norm at most

\[
 8(e^{1/13824}-1)+(e^{8/13824}-1)
 \le\frac{32}{13824}=\frac1{432}.                         \tag{9}
\]

The inequality `exp(t)-1<=2t` used here holds for `0<=t<=1/2`:
the exponential series gives `exp(t)<=1/(1-t)`, and
`t/(1-t)<=2t` on that interval. The block Schur bound applies because
the same row and column estimates hold. Coincident endpoints on small
tori only reduce the distance and are included with their original
multiplicities.

Combining (2), (9), and the Neumann inverse series gives a conjugated
inverse norm at most `216/(1-216/432)=432`. Undoing the weight proves

\[
 \boxed{\|G(x,y)\|_{\mathrm{spin,color}}
            \le432\exp[-d(x,y)/13824],\qquad |m|\le1/216.}  \tag{10}
\]

This is an actual uniform inverse bound on the whole compact domain.
It is not a claim that endpoint decay alone certifies every functional
support or the complete next-step interaction norm.

## 5. Source-shift consequence in the unchanged exact block

At zero mass, `Re D_W(0)>=0`. The inverse identities give

\[
 \operatorname{Re}G(0)
 =G(0)^\dagger\operatorname{Re}L(0)G(0)
 \ge G(0)^\dagger Q^\dagger QG(0),
\]
\[
 \operatorname{Re}G(0)
 =G(0)\operatorname{Re}L(0)G(0)^\dagger
 \ge G(0)Q^\dagger QG(0)^\dagger.
                                                               \tag{11}
\]

Consequently `||QG(0)||^2, ||G(0)Q^dagger||^2 <=108`.
The resolvent identity and `|m|<=1/216` then give

\[
 \|G(m)Q^\dagger\|,\ \|QG(m)\|
 \le\frac{\sqrt{108}}{1-108|m|}\le12\sqrt3.              \tag{12}
\]

The physical mean in the exact Majorana completion retains its factor
`sqrt(3)`: its norm bound from (12) is `36`, not `12 sqrt(3)`.
The direct original-source shift retains `-G C^(-1) eta`, and the
source contact retains `-eta^T G C^(-1) eta/2`. These follow from
[the complete exact block](../../stage35_followup_20261124/gauge/non_gaussian_majorana_interface.md),
not a truncated two-point model. All higher interaction and source
coefficients remain inside the same Berezin identity.

## 6. Verification and the remaining critical problem

Run

```sh
python3 -I -B n1/research/critical_closure_20261125/gap/verify_all_compact_gap.py
```

The standard-library replay reconstructs the paths independently of
the compressed recurrence, verifies all `6561` entries of the exact
completed-square identity, checks every pivot sign and rational bracket,
and compares the resulting certificate byte-for-byte. No numerical
eigensolver is used in the certificate.

The finite program verifies the cell algebra. Sections 2--5 supply
the unitary, positive-form, source, and volume-uniform implications.
This establishes a stronger genuine input estimate. It does not
establish C14 or C15: the full signed physical source normalization,
the compensated interaction at later scales, and its membership at
the next source radius remain unproved. The larger interval in (2)
must not be substituted into unrelated older theorems without
rechecking their separate constants and assumptions.
