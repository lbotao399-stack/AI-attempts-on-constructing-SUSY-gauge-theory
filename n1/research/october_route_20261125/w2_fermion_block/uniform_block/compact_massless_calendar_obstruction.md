# A massless compact-field obstruction on October-compatible even lattices

Task: W2, Issue #116. Human operator: Li Botao. Author: ChatGPT,
GPT-6 Astra Pro, agent `/root/uniform_block`. The even-calendar construction
was corrected during independent review by agent `/root/body_soul`.
This separate result does not alter the signed one-step covariance proof.
It uses the unchanged canonical physical kernel and N15's raw centered
shortest-path average. Every lattice site has all four spin and three
adjoint-color coordinates. No source or Grassmann coefficient is removed.

Inputs are PR #124 at `17afe8b9a789252b287ff4faab11af546ad16052` (N15),
canonical exact blocking at `82be13a88f2fc0b8f30fa39f2201da0fc538b63f`,
and `composition_and_normalization.md`. The matrices `D_W`, `Q`,
`gamma_mu`, `C`, and the oriented physical kernel keep those definitions.
Here `b=3^j` is the canonical total scale factor, with integer `j>=1`.
The symbols `D_j` and `c_b` refer to the actual composed physical quadratic
operator and its matrix contact coefficient. Every norm is the Euclidean
operator norm on the complete finite spin-color space.

## 1. An actual compact thermal background at bare mass zero

Choose every fine lattice side to have length `12 H b`, with any positive
integer `H`. Each intermediate side is `12 H 3^(j-r)`, and the side after
the tested next block is `4 H`.
Thus every side is divisible by four, as required by N15 section 7's
inherited October arithmetic: period `4 H` times an odd power of three.
The fermion has the original antiperiodic temporal seam.

This states arithmetic compatibility, not a construction of an entire
October `Calendar` instance. Its additional patch-radius and size `Fits`
inequalities remain separate hypotheses. The proof holds for every `H`,
with constants independent of `H`; the period can therefore be enlarged
to meet any prescribed finite collection of lower size requirements.
For every actual fitting calendar with these sides, the same result
applies without changing the fields or the estimates.

Set all temporal gauge links to `I`, except those on that seam, where
every temporal link is `i sigma_3`. Set the spatial links, at every site, to

\[
 U_1=\exp\!\left(-\frac{i\pi}{3b}\sigma_1\right),\qquad
 U_2=\exp\!\left(-\frac{i\pi}{3b}\sigma_2\right),\qquad U_3=I.
 \tag{1}
\]

At each substep use the straight ordered products of the same original
links for the coarse links. Thus the two coarse spatial adjoint angles
at input level `r` are `2 pi 3^r/(3b)`. The temporal coarse links remain
identity except for the inherited `i sigma_3` seam. The location of that
seam may be chosen at a common cell boundary; relocating it by the
prescribed sign gauge transformation changes none of the conclusions.

N15's adjoint convention is
`Ad(U)_{ab}=tr(sigma_a U sigma_b U^dagger)/2`. The seam-decorated temporal
transport there is

\[
 -\operatorname{Ad}(i\sigma_3)=\operatorname{diag}(1,1,-1).
 \tag{2}
\]

The two fine spatial adjoint shifts on a spatially constant field are

\[
 \begin{pmatrix}1&0&0\\0&\cos(2\pi/(3b))&-\sin(2\pi/(3b))\\
 0&\sin(2\pi/(3b))&\cos(2\pi/(3b))\end{pmatrix},
 \quad
 \begin{pmatrix}\cos(2\pi/(3b))&0&\sin(2\pi/(3b))\\0&1&0\\
 -\sin(2\pi/(3b))&0&\cos(2\pi/(3b))\end{pmatrix}.
 \tag{3}
\]

Take a field constant in every coordinate, with unit color vector
`(1,i,0)/sqrt(2)`, tensored with any unit spinor satisfying
`gamma_1 gamma_2 s=i s`. The two spin eigenspaces have dimension two:
`(gamma_1 gamma_2)^2=-I` and conjugation by `gamma_1` exchanges them.
The two spatial antisymmetric generators send this color vector to
`i e_3/sqrt(2)` and `-e_3/sqrt(2)`. Their Dirac contribution vanishes:

\[
 i\gamma_1s-\gamma_2s=0.
 \tag{4}
\]

The seam-decorated temporal shift is the identity on this field, so
both its temporal Dirac and temporal Wilson contributions vanish.
The two spatial Wilson contributions sum to `1-cos(2 pi/(3b))`.
The unit normalized fine section just specified is consequently a
reducing eigenvector of `D_W(0)` and its adjoint, with eigenvalue

\[
 1-\cos(2\pi/(3b))=2\sin^2(\pi/(3b))>0.
 \tag{5}
\]

In fact `Re D_W(0)>0` on the complete finite lattice. Equality in the
covariant Laplacian would require, at every time, a common complex
eigenvector of both spatial rotations in (3), after partial spatial
Fourier transformation. Their eigenvector lists are
`e_1, e_2+i e_3, e_2-i e_3` and
`e_2, e_1+i e_3, e_1-i e_3`. They have no common line at this angle,
whose sine is nonzero. Thus equality is impossible for a nonzero field.

## 2. Exact path-average action on the spatially constant sector

Consider the whole subspace of fields constant in the three spatial
coordinates, with arbitrary time dependence and all twelve color-spin
coordinates. On it, the signed temporal shift and its inverse are
diagonal in color, including their seam signs. At level `r`, the sums of
the two signed spatial directions are

\[
 2\operatorname{diag}(1,\cos(2\pi3^r/(3b)),\cos(2\pi3^r/(3b))),
\]
\[
 2\operatorname{diag}(\cos(2\pi3^r/(3b)),1,\cos(2\pi3^r/(3b))),
 \qquad2I.
 \tag{6}
\]

All three matrices commute with `T_0+T_0^{-1}` on this subspace. For a
chosen subset of nonzero endpoint coordinates, sum their signs before
averaging their shortest-path orders. Distributivity gives the product
of their signed-direction sums in each order. Since the sums commute,
each order gives the same product. The whole raw centered average is
therefore exactly

\[
 \left.\frac19(I+T_0+T_0^{-1})
  (I+T_1+T_1^{-1})(I+T_2+T_2^{-1})(I+T_3+T_3^{-1})
 \right|_{\text{coarse centers}}
 \tag{7}
\]

on this entire subspace. Individual directional transports need not
commute; only the sign sums used in this expansion commute.

On the constant field of section 1, the temporal factor is three. The
two spatial factors multiply its first two colors by
`3(1+2 cos(2 pi 3^r/(3b)))`, and the remaining spatial factor is three.
The coefficient `1/9` in (7) gives the coordinate amplitude
`3(1+2 cos(2 pi 3^r/(3b)))`. Converting unit normalized fine and coarse
sections uses the square-root volume ratio `1/9`. Thus each step acts
on these normalized sections by

\[
 \frac{1+2\cos(2\pi3^r/(3b))}{3}.
 \tag{8}
\]

This norm conversion is not a new field normalization. The full product
`Q_b` maps the selected unit fine section to its corresponding unit
coarse section times the exact positive number

\[
 \begin{aligned}
 \prod_{r=0}^{j-1}\frac{1+2\cos(2\pi3^r/(3b))}{3}
 &=\frac1b\prod_{r=0}^{j-1}
    \frac{\sin(\pi3^{r+1}/(3b))}{\sin(\pi3^r/(3b))}\\
 &=\frac{\sqrt3}{2b\sin(\pi/(3b))}.
 \end{aligned}                                                    \tag{9}
\]

At the next input, `r=j`, the spatial angles equal `2 pi/3`. The two
spatial factors in (7) then are

\[
 \operatorname{diag}(3,0,0),\qquad
 \operatorname{diag}(0,3,0).
 \tag{10}
\]

Their product is zero. The actual next `Q` therefore annihilates the
**entire spatially constant sector**, with arbitrary temporal fields
and all spin-color coordinates, on this even thermal lattice.

## 3. The actual next fluctuation inverse grows with the number of substeps

The physical matrix-contact composition identity is

\[
 D_j^{-1}=c_b+\frac1bQ_bD_W(0)^{-1}Q_b^T,\qquad
 \frac13 I\le c_b\le\frac12 I.
 \tag{11}
\]

The transpose in (11) is the Hermitian adjoint in the original real
coordinate basis. Under unitary partial Fourier transformations it
becomes the corresponding Hermitian adjoint between those bases; no
bilinear Fourier pairing is used in the norm estimate.

Since `Re D_W(0)>0`, its inverse is accretive. Equation (11) therefore
has real part at least `I/3`. This proves invertibility and accretivity
of every intermediate physical `D_r`, and hence of each fluctuation
`D_r+Q_r^T Q_r`. Every Schur step in this example actually exists.

The reducing fine eigenvector in (5) supplies an orthogonal positive
summand to `Re D_W(0)^{-1}`. For its corresponding unit coarse vector,
the real part of the quadratic form in (11) is at least

\[
 \frac1b
 \frac{\left(\dfrac{\sqrt3}{2b\sin(\pi/(3b))}\right)^2}
      {2\sin^2(\pi/(3b))}
 =\frac3{8b^3\sin^4(\pi/(3b))}.
 \tag{12}
\]

The background and the centered blocks intertwine spatial translations
at their own spacing. Thus the actual `D_j` and its adjoint preserve
the entire spatially constant sector. On that sector the next `Q^TQ`
vanishes by (10), so it is reducing for `D_j+Q^TQ` and its inverse there
is exactly `D_j^{-1}`. It follows that

\[
 \boxed{\quad
 \|(D_j+Q^TQ)^{-1}\|
 \ge\frac3{8b^3\sin^4(\pi/(3b))}
 >\frac{243}{8\pi^4}\,b,
 \qquad b=3^j.\quad}                                           \tag{13}
\]

The strict inequality uses `0<sin(t)<t` at `t=pi/(3b)`. There can be no
positive all-substep accretivity margin, nor bounded inverse norm,
uniform over **all real compact backgrounds** on these even lattices,
even at bare mass zero. All intermediate matrices exist, every lattice
side is divisible by four, and the physical normalization is unchanged.

This is a domain obstruction. It does not refute a physical RG on a
quantitatively restricted gauge domain or a large-field construction.
The bare all-compact theorem remains correct. No interacting-trajectory
claim or milestone credit follows here.

## 4. Exact plaquette sizes in the inherited chord convention

The definition `chord` in `YM/Gauge/MatrixGroup.lean` at October source
`3456e5e75cf8d4cd558955a5c7638fba2d68f464` is the Frobenius norm divided
by the square root of the representation dimension. Its `chord_price`
identity gives, in the fundamental SU(2) representation,

\[
 \operatorname{chord}(U_\square)^2
 =2-\operatorname{Re}\operatorname{tr}U_\square.
 \tag{14}
\]

Conjugation by the temporal seam `i sigma_3` reverses both spatial link
exponents. A seam-spatial plaquette therefore is
`exp(2 i pi sigma_mu/(3b))`, for `mu=1,2`, or its inverse. Its trace and
chord are exactly

\[
 2\cos(2\pi/(3b)),\qquad 2\sin(\pi/(3b)).
 \tag{15}
\]

For a spatial 12 plaquette, the Pauli products give the trace

\[
\begin{aligned}
2\big(&\cos^4(\pi/(3b))
 +2\cos^2(\pi/(3b))\sin^2(\pi/(3b))
 -\sin^4(\pi/(3b))\big)\\
 &=2-4\sin^4(\pi/(3b)).
\end{aligned}
\]

Its chord is `2 sin^2(pi/(3b))`. Every other plaquette is the identity.
Thus the maximum fine chord is exactly `2 sin(pi/(3b))<2 pi/(3b)`.
At the tested `b`-coarse scale, a seam-spatial plaquette instead has chord

\[
 2\sin(\pi/3)=\sqrt3.                                      \tag{16}
\]

Fine plaquette smallness alone therefore does not preserve a small
coarse-field domain on this family. A valid uniform domain invariant
must control the actual coarse plaquettes or supply the corresponding
large-field treatment. This example does not assert membership in an
October small-field domain or prove any full `Calendar.Fits` instance.
