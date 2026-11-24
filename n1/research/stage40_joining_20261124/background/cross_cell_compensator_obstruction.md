# An actual transverse-link obstruction to a weak product-reference compensator

**24 November 2026. Human operator: Li Botao. AI author: ChatGPT,
GPT-6 Astra Pro, background-locality agent. Task: Issue 27.**
Input: `3a1ef24ce9aa14136449c3935b159c9be1332f9c`.

The companion
[normalized compact reference theorem](analytic_normalized_compact_reference.md)
does produce a complete analytic cell-product reference. This note tests
its remaining small-compensator hypothesis on an actual Wilson block.
That hypothesis fails quantitatively. The cross-cell Gaussian must be
resummed or treated in a genuine strong-block construction.

This is not an obstruction to the existence of the target theory or to
the compact reference itself. It excludes a specific placement of every
compensating term into the previously stated small weak-factor ball.

## 1. Two actual nonforest links on the complete periodic lattice

Take the fine torus with periods `(6,6,6,6)`, hence sixteen side-three
coarse cells. Retain the complete increasing-coordinate forests, the
antiperiodic temporal Majorana sign, the full lifted fine Pfaffian, and
all normalized 81-path kernels. The coarse field is identity.

Choose the links

\[
 e=((2,1,1,0),0),\qquad f=((3,1,1,0),1).
 \tag{1}
\]

The first is a boundary-crossing link. The second lies in the adjacent
cell and is not a forest link: its offset has nonzero coordinate two,
whereas its direction is one. The two links belong to different
complete cells.

Their unique common positively oriented plaquette is based at
`(2,1,1,0)` in directions `(0,1)`, and both occur with positive sign.
Each belongs to six plaquettes in total. Every other plaquette depends
on at most one of the two selected link arguments.

In forest coordinates, every normalized-kernel path in direction `mu`
reduces to its three parallel direction-`mu` links: its two root
connectors are forest links and have been fixed by the exact forest
coordinate change. Therefore no kernel numerator **or full denominator**
depends on both links (1), whose directions differ.

These facts are independently enumerated by
[verify_cross_cell_compensator.py](verify_cross_cell_compensator.py).
The program checks all 7,776 positive plaquettes and all 5,184 kernel
paths of this complete finite torus, using the pinned original forest
word routine. The resulting
[certificate](cross_cell_compensator_certificate.json) has exactly one
common plaquette and zero kernel blocks containing both selected links.

## 2. The complete mixed gauge contribution at finite coupling

Evaluate the required functions on the two-parameter family in which
these two links are `exp(i g a sigma/2)` and `exp(i g b sigma/2)` for
one unit Pauli direction, and all other relative links are identity.
This is a test of a bound on the full compact field domain, not a change
of regulator or a removal of any integration variable.

The mixed four-value difference means the value at `(a,b)`, minus
the values at `(a,0)` and `(0,b)`, plus the value at `(0,0)`.
By section 1, only the common plaquette contributes to this difference
of the conditional gauge action. In the source convention
`S_W=2 sum_p ||1-U_p||^2`, it is exactly

\[
 4\left[\cos(ga/2)+\cos(gb/2)
                         -\cos(g(a+b)/2)-1\right].
 \tag{2}
\]

At `a=b=1`, division by `g^2` gives

\[
 \boxed{\quad
 \frac{8\cos(g/2)[1-\cos(g/2)]}{g^2}.
 \quad}                                                       \tag{3}
\]

No asymptotic truncation is used for the lower bound. For `0<g<=1`,
Taylor's integral inequalities give

\[
 \cos(g/2)\ge1-g^2/8\ge7/8,
 \qquad
 1-\cos(g/2)\ge g^2/8-g^4/384\ge(47/384)g^2.
\]

Consequently

\[
 \boxed{\quad
 \frac{8\cos(g/2)[1-\cos(g/2)]}{g^2}
                   \ge\frac{329}{384}.
 \quad}                                                       \tag{4}
\]

The symbolic certificate also checks the exact free mixed Hessian
coefficient `1`. Its finite-coupling assertion is (4), not an inference
from that free coefficient alone.

## 3. The full fine Pfaffian cannot remove the lower bound

Use `A_2` exactly as in the pinned
[all-compact Pfaffian Hessian theorem](../../stage35_followup_20261124/compact/all_compact_pfaffian_hessian.md),
equations (7)–(8). It bounds the Euclidean operator norm of the Hessian
of the full oriented fine-Pfaffian logarithm on the entire compact
field domain and on `|m|<=1/2592`.

Integrating its mixed derivative over the rectangle of side lengths
`g,g` gives

\[
 \left|\Delta_{e,f}\log\mathcal W_f\right|\le A_2g^2.
 \tag{5}
\]

The selected links are among the original unconstrained nonforest
variables, so the cited estimate applies directly. The complete spinor,
color and temporal-spin structure in `mathcal W_f` is unchanged.

For

\[
 0<g\le1,\qquad A_2g^2\le\frac{329}{768},
 \tag{6}
\]

the actual scalar lifted logarithm therefore has mixed difference
satisfying

\[
 \boxed{\quad
 \left|\Delta_{e,f}
       [-\mathcal S/g^2+\log\mathcal W_f]\right|
                           \ge\frac{329}{768}.
 \quad}                                                       \tag{7}
\]

Each original Haar density and every normalized gauge-kernel term has
zero mixed difference for these two links. All coarse-dependent scalar
constants also cancel because the coarse field is fixed.

The scalar coefficient used in (7) is one coefficient of the required
complete exterior/source norm. Its lower bound already excludes a
claimed bound on that full norm. No other source coefficient is
discarded from the physical density.

## 4. Contradiction with the all-weak weighted ball

Let any strictly positive reference factor into complete cells, including
arbitrary within-cell correlations and any of the soft weights in the
companion theorem. Its scalar logarithm has zero mixed difference across
the cells containing `e` and `f`. Thus its **exact** compensator inherits
the lower bound (7).

Suppose that entire compensator could be represented only by the weak
factors of the earlier weighted product theorem, with any `b>0`.
Their weights would obey at least

\[
             \sup_x\sum_{A\ni x}e^{3b|A|}m_A\le b/4.
 \tag{8}
\]

This drops only the additional positive normalized-reference weight
from the actual criterion, so that criterion implies (8).

Use the soft chordal cell weights at the chosen real center. On the
whole test rectangle `0<=a,b<=1`, each excited cell has only one
nonidentity link and

\[
 \frac{\sum_{l\in x}\|1-U_l\|^2}{g^2r^2}
                  \le\frac1{4r^2}.
 \tag{9}
\]

At `r^2>=1`, the product of the allocated good-weight powers for any
label is at least `e^(-1)`; all other cells have good weight one.
The definition of its complete weighted norm therefore gives

\[
                         |w_A|\le e\,m_A
\]

on this rectangle. For any label touching both cells, `|A|>=2`, and
(8) gives

\[
 |w_A|\le\frac e4 b e^{-6b}\le\frac1{24}<\frac12.
\]

The second bound uses the exact maximum of `b exp(-6b)`, attained at
`b=1/6`. The logarithm branch near the identity is therefore well defined
throughout the rectangle for every mixed label and obeys

\[
                    |\log(1+w_A)|\le2e\,m_A.
 \tag{10}
\]

Only labels depending on both cell arguments contribute to the mixed
four-value difference. Each such difference costs at most four times
the supremum in (10). Hence (8) implies

\[
 \begin{split}
 |\Delta_{e,f}\log(\text{complete compensator})|
 &\le8e\sum_{A\ \mathrm{touching\ both\ cells}}m_A\\
 &\le2eb e^{-6b}\le\frac13=\frac{256}{768}.
 \end{split}                                                   \tag{11}
\]

This contradicts `329/768` in (7). Thus the weak-ball hypothesis cannot
hold for the entire product-reference compensator in the stated regime,
for **any** positive support exponent `b`. Merely changing that exponent
does not repair the smallness gate.

This conclusion does not forbid extracting and retaining a strong
cross-cell Gaussian reference outside that weak family. It proves why
that operation, or an equally complete strong-block treatment, is needed.
The complete normalized analytic reference theorem remains valid.

## 5. Reproducibility and next estimate

The exact finite program was run with

```sh
python3 -I -B n1/research/stage40_joining_20261124/background/verify_cross_cell_compensator.py
```

It passed and wrote the linked JSON certificate. The finite program
checks the actual word supports, the trigonometric identity, the free
mixed coefficient, and the rational constant arithmetic. The imported
all-compact Pfaffian theorem and inequalities (4)–(11) are analytic
arguments, not conclusions certified by finite enumeration.

The next missing construction must resum the actual cross-cell
quadratic while preserving the fixed compact integration domain,
the complete changing-law coefficient norm and all scalar normalizers.
Neither the validity of a cell-product reference nor small analytic
coarse radii eliminates this strong term. No score change is claimed.
