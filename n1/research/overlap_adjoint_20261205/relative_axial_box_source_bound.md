# Relative axial gauge and the full source integral on larger fine boxes

Issue #305; task `overlap-adjoint-20261205`; adjoint overlap C14/C18.
Human operator: Li Botao. Derivation: ChatGPT GPT-6 Astra Pro,
`/root/overlap_sources`. Input: main
`5a620493a0e5f4989ec6ce00855f7a285c111afc`, especially
[the original box comparison](massless_box_source_normalization.md) and
[the marked comparison](charged_fillings_vacuum_units.md).

The original zero-mass measure, thermal seam, every terminal source and
all admitted fillings are retained. The new conditional estimate replaces
the reference-energy requirement proportional to `L^(-8)` by one
proportional to `L^(-2)`, and its width condition by

\[
 L^6\log\beta=o(\beta).
\tag{1}
\]

It does not prove a probability bound for the class of reference exteriors.

## 1. Relative gauge with a squared-link estimate

Use a nonwrapping box with vertices in `{0,...,L}^4`, where `L` is a
positive integer. Let the admitted fields `V` and `U_0` agree on every
boundary edge. Their full box Wilson energies are those in the original
box comparison. We prove that, if

\[
 E_{\rm box}(V)+E_{\rm box}(U_0)\le\frac1{16L^2},
\tag{2}
\]

there is a site gauge transformation `g`, equal to the identity on every
boundary vertex, such that

\[
 \sum_{e\ {\rm in\ the\ box}}\|V^g_e-(U_0)_e\|^2
 \le70L^2\big[E_{\rm box}(V)+E_{\rm box}(U_0)\big].
\tag{3}
\]

The norm is the fundamental operator norm. For an `SU(2)` matrix its
squared chord from the identity equals twice its Wilson deficit.
No gauge change of an integration domain is made in this argument.

Write a vertex as `(s,a)`, where `s` is its first coordinate and `a`
contains the other three. Let `T_U(s,a)` be the fundamental parallel
transport along the straight first-coordinate column from `(0,a)` to
`(s,a)`. Transform `U` by these column transports. Its first-coordinate
links become the identity; denote the transformed transverse links by
`\widetilde U_i(s,a)`. At `s=0` the transformed fields have the same
transverse links, namely the original boundary links. In the formulas
below these are written `(U_0)_i(0,a)`.

An axial transformed transverse link at height `s` differs from its
bottom link by at most the sum of the fundamental plaquette chords on
the `s` faces of its first-coordinate strip. This follows by the exact
ordered plaquette product and telescoping products of unitary matrices.
Squaring by Cauchy--Schwarz, then summing over the heights, gives

\[
 \sum_{a,i>1}\sum_{s=1}^{L-1}
 \|\widetilde U_i(s,a)-(U_0)_i(0,a)\|^2
 \le2L^2 E_{\rm box}(U),\qquad U=V,U_0.
\tag{4}
\]

For the top row alone the corresponding bound is `2L E_box(U)`.
Each face of type `(1,i)` enters exactly its own column strip; the
summation does not increase its multiplicity beyond the displayed
factor `L^2`.

The column-holonomy discrepancy `T_V(L,a)T_{U_0}(L,a)^{-1}` is the
identity when `a` is on the boundary of the three-dimensional
cross-section. The two transformed top links satisfy

\[
 \widetilde V_i(L,a)
 =T_V(L,a)T_{U_0}(L,a)^{-1}\widetilde{U_0}_i(L,a)
   T_{U_0}(L,a+\widehat i)T_V(L,a+\widehat i)^{-1}.
\tag{5}
\]

Consequently the squared covariant differences against the common
bottom links obey

\[
 \begin{split}
 &\sum_{a,i>1}
 \big\|T_V(L,a)T_{U_0}(L,a)^{-1}
 -(U_0)_i(0,a)T_V(L,a+\widehat i)T_{U_0}(L,a+\widehat i)^{-1}
              (U_0)_i(0,a)^{-1}\big\|^2\\
 &\hspace{15mm}\le4L\big[E_{\rm box}(V)+E_{\rm box}(U_0)\big].
 \end{split}
\tag{6}
\]

Indeed the norm of each difference is at most the sum of the two
top-to-bottom strip errors, and `(x+y)^2<=2x^2+2y^2` proves (6).
This step allows arbitrary common bottom links.

The scalar function `\|T_V(L,a)T_{U_0}(L,a)^{-1}-1\|` vanishes on the
cross-section boundary.
Its scalar nearest-neighbor difference is no larger than the
corresponding covariant difference in (6), by unitary invariance and
the reverse triangle inequality. The one-dimensional telescoping
bound along any one cross-section coordinate therefore gives

\[
 \sum_a\|T_V(L,a)T_{U_0}(L,a)^{-1}-1\|^2
 \le4L^3\big[E_{\rm box}(V)+E_{\rm box}(U_0)\big].
\tag{7}
\]

For the maximum, join `a` to the boundary along at most `L` such
edges. Covariant transport preserves the norm and transports the
identity to itself. Cauchy--Schwarz on this path gives

\[
 \max_a\|T_V(L,a)T_{U_0}(L,a)^{-1}-1\|
 \le2L\sqrt{E_{\rm box}(V)+E_{\rm box}(U_0)}\le\frac12.
\tag{8}
\]

The principal logarithm is thus defined at all these matrices.
Its power series about the identity gives a Lipschitz constant two
on this set: the norm of the difference of the logarithms is
bounded by the norm of the matrix difference times
`\sum_{n=1}^{\infty}(1/2)^{n-1}=2`. The Duhamel integral for the
difference of two exponentials bounds it by the norm of the
difference of their anti-Hermitian exponents, since both surrounding
exponential factors are unitary. Thus taking a real power between minus one
and zero has Lipschitz constant two and commutes with conjugation.

In the axial frames multiply `V` by the site matrices
`[T_V(L,a)T_{U_0}(L,a)^{-1}]^{-s/L}`.
Transform the result back by the inverse `U_0` column frame. Explicitly,

\[
 g(s,a)=T_{U_0}(s,a)^{-1}
        [T_V(L,a)T_{U_0}(L,a)^{-1}]^{-s/L}T_V(s,a).
\tag{9}
\]

It is the identity at `s=0`, at `s=L`, and on every side boundary.
The squared discrepancy of the first-coordinate links sums to at
most

\[
 \frac4L\sum_a\|T_V(L,a)T_{U_0}(L,a)^{-1}-1\|^2
 \le16L^2\big[E_{\rm box}(V)+E_{\rm box}(U_0)\big].
\tag{10}
\]

For a transverse link insert the common bottom link between the
two axial fields. Its discrepancy is at most the sum of the `V`
strip error, the `U_0` strip error, and twice the covariant difference
in (6). Apply `(x+y+z)^2<=3(x^2+y^2+z^2)`. Equations (4) and (6),
with at most `L` nonboundary heights, bound the total transverse
squared discrepancy by

\[
 3(2+16)L^2\big[E_{\rm box}(V)+E_{\rm box}(U_0)\big]
 =54L^2\big[E_{\rm box}(V)+E_{\rm box}(U_0)\big].
\tag{11}
\]

Together (10) and (11) prove (3). For `L=1` all edges are boundary
edges and the statement is immediate.

## 2. A squared-link marked resolvent estimate

There is a strengthening of equation (3) in
[the marked comparison](charged_fillings_vacuum_units.md).
Use the explicit allowed contour `|z-7|=13/2`, and assume its
reference endpoint Hilbert--Schmidt bound is `A>0` on this contour.
The original defining-kernel bounds `H^2>=1/2` and `\|H\|<=13`
put this circle at distance at least `1/\sqrt2-1/2` from every
admitted spectrum. Hence each resolvent has norm at most
`2(1+\sqrt2)`, and the contour length divided by `2\pi` is
`13/2`. Then

\[
 \|D(U_0)^{-1}[D(V)-D(U_0)]\|
 \le104(1+\sqrt2) A\left(\sum_{e\ {\rm changed}}
                       \|V_e-(U_0)_e\|^2\right)^{1/2}.
\tag{12}
\]

The constant is independent of the number of changed edges, the box
and the cutoff. The same proof bounds the Hilbert--Schmidt norm on the
left. To prove it, use exactly the two-endpoint Wilson resolvent
identity and the fixed contour from that source. In a given block
column of the changed Wilson stencil there are at most eight
nearest-neighbor hopping blocks. Each changes in norm by at most
twice the fundamental link chord. The marked reference inverse
times the column injection at each neighboring endpoint has
Hilbert--Schmidt norm at most `A`. The squared norm of the sum of
at most eight block contributions is at most eight times their
squared-norm sum. Sum over the input site columns. Each oriented
edge appears a fixed number of times, so the result is bounded
by `64A^2` times the squared-link sum in (12): the factor eight
counts incoming hops, the factor four bounds the squared adjoint
chord, and the factor two counts the two hops of each gauge link.
Right
multiplication by the outgoing Wilson resolvent costs its uniform
contour norm. Contour integration gives the exact prefactor
`8\cdot2(1+\sqrt2)\cdot13/2=104(1+\sqrt2)` in (12).

The trace-norm bound from the original marked comparison remains
valid, and its termwise version is `CA` times the sum of the
individual changed-link chords. These estimates use the reference
inverse only and permit outgoing physical zero modes.

## 3. Integrating all fillings of a larger box

Keep the full reference inverse and marked endpoint assumptions in
the original box comparison, including `\|D(U_0)^{-1}\|<=AN` and
the marked bound on every edge of the closed box. Replace its
reference-energy assumption by

\[
 E_{\rm box}(U_0)\le\frac{c_A}{4L^2}.
\tag{13}
\]

Choose the original threshold constant explicitly as

\[
 c_A=\min\left\{\frac1{115200},\,
 \frac1{3785600(3+2\sqrt2)A^2}\right\}.
\tag{13a}
\]

If a filling has
`E_box(V)<=c_A/L^2`, (3) and (12), in the relative gauge (9), give

\[
 \|D(U_0)^{-1}[D(V^g)-D(U_0)]\|
 \le104(1+\sqrt2)A\sqrt{(175/2)c_A}\le\frac12.
\tag{14}
\]

This gauge is the identity on the boundary and can be extended by
the identity outside. It may move frozen interior links, which is
irrelevant because (14) is only a spectral comparison. The marked
reference hypothesis was assumed on all box edges. Thus the
original outgoing matrix has inverse norm at most `2AN`.

Use the original terminal source density `T_b`, physical strength
`t=(b c_b)^{-1}`, rank `r`, `c_b=(1-b^{-1})/2`, and `N=32b`,
`b>=3`. The complete finite-rank determinant inequality gives

\[
 \frac{T_b(V)}{p(V)}
 \le c_b^{r/2}(1+2ANt)^{r/2}
 =(c_b+64A)^{r/2}
 \le\left(\frac{1+128A}{2}\right)^{r/2}.
\tag{15}
\]

Only the norm and rank of the original terminal averaging map enter;
all its changed paths and contacts remain present.

For the remaining fillings, the original trace comparison gives
`T_b(V)<=p(U_0) exp[C_A(L^4+r)]` everywhere on the admitted support,
including physical zero modes. Restrict the denominator to the
ordinary product link balls of radius `\beta^{-1/2}` around the
raw reference. Their Haar cost is `C L^4(1+\log\beta)`. The relative
vacuum perturbation has norm at most `C_A L^2/\sqrt\beta`, and its
logarithmic Pfaffian cost is at most `C_A L^4/\sqrt\beta`. All
affected reference plaquette chords are at most `1/480` by
(13)--(13a). For `\beta>=1920^2` their changes in these link balls
are at most `4/\sqrt\beta<=1/480`. They therefore stay in the
closed `1/240` plaquette ball, where the original convolution
factor has a positive minimum. To see positivity even on this
closed ball, take the principal square root of the plaquette:
it and its inverse translate have chord strictly below `1/240`,
so the defining convolution integrand is positive in a neighborhood
of that square root. Continuity and compactness give the minimum.
The gauge convolution cost remains at most `C L^4`, and the
reference-to-ball Wilson exponent changes by at most

\[
 C\sqrt{\beta L^4 E_{\rm box}(U_0)}+CL^4.
\]

Each high-energy filling differs from the reference by at least
`3c_A/(4L^2)` in box Wilson energy. Hence the exact original
conditional integrals obey

\[
 \frac{\displaystyle\int_{E_{\rm box}>c_A/L^2}
                          T_b\,d\mu_{\beta\mid\mathrm{ext}}}
 {\displaystyle\int p\,d\mu_{\beta\mid\mathrm{ext}}}
 \le\exp\!\left[
 -\frac{3c_A\beta}{4L^2}
 +C_{A,r}(1+L^4\log\beta)
 +C\sqrt{\beta L^4E_{\rm box}(U_0)}\right].
\tag{16}
\]

Under (1), the second positive term divided by `\beta/L^2`
tends to zero. By (13), the final term divided by `\beta/L^2`
is at most `C_A L^3/\sqrt\beta`, which also tends to zero.
The lower-ball inverse perturbation tends to zero as well.
Consequently (15)--(16) prove, for all sufficiently large cutoffs,

\[
 \int T_b\,d\mu_{\beta\mid\mathrm{ext}}
 \le\left[1+\left(\frac{1+128A}{2}\right)^{r/2}\right]
       \int p\,d\mu_{\beta\mid\mathrm{ext}}.
\tag{17}
\]

As in the original theorem, `\beta/\log N` stays in a fixed compact
positive interval. Unchanged zero gauge factors give the raw
inequality with both sides zero. Otherwise the lower ball makes
the denominator positive. All constants are uniform over the
specified exterior class and any sequence of widths obeying (1).
The existing top-word domination extends (17) to every coordinate
coefficient of the complete fixed-resolution terminal algebra,
with arbitrary bounded fine-gauge spectators.

For example, for every fixed `0<\epsilon<1`, widths

\[
 L_N=\left\lfloor
       (\beta_N/\log\beta_N)^{(1-\epsilon)/6}\right\rfloor
\]

obey (1) once they are positive. Their reference-energy allowance
is (13). No statement about the probability of the complement of
these qualifying exteriors is obtained. C14/C18 remain open under
their full unchanged acceptance statements.

## Verification and attribution

`check_relative_axial_box.py` checks the boundary-fixed gauge
identity, exact gauge invariance of each plaquette, and inequality
(3) on rational, noncommuting `SU(2)` fixtures for `L=2,3,4`.
These three fixtures include an arbitrary pure-gauge reference frame.
A fourth fixture at `L=3` has a curved reference with noncommuting
bottom and top boundary links, again placed in a non-small common
gauge frame. The latter tests the covariant comparison beyond a
flat reference.
The actual replay command was

```sh
python3 -I -B n1/research/overlap_adjoint_20261205/check_relative_axial_box.py --output n1/research/overlap_adjoint_20261205/relative_axial_box_receipt.json
```

All four fixtures passed: respectively 216, 768, 2,000 and 768
edges, and 216, 864, 2,400 and 864 square faces. In the curved
reference fixture all 864 reference plaquettes are nonidentity.
Each equality and inequality uses exact rational arithmetic.
These finite checks supplement the analytic proof; they do not
certify the cutoff-uniform source bound or close a score gate.

Signed: ChatGPT GPT-6 Astra Pro `/root/overlap_sources`,
5 December 2026 (Asia/Shanghai).
