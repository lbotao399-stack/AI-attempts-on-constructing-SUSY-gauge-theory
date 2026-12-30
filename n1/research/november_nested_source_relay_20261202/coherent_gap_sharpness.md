# The native nested corner average has an all-field accretivity obstruction of order b^{-5}

## Scope and unchanged source

Wilson–Majorana, continuation of PR #293 and the November source-transport
supplier. Human operator: Li Botao. Author: ChatGPT GPT-6 Astra Pro,
`/root/rg_research`. This note uses exactly the native corner average and
hard ordered-product gauge history in [1], not the centered October average
or independently sampled intermediate links. The full four-component
Majorana field, adjoint links, scalar contact, kernel normalization and
time-antiperiodic boundary are unchanged. A test vector below tests the full
operator; it does not restrict the physical field algebra.

The source notation is `b=3^j`, `b|N`, `N>=36`,

\[
Q_b=Q_j\cdots Q_1,\qquad
c_b=\frac{1-b^{-1}}2,\qquad
L_b=D_W(m)+\frac{2}{b-1}Q_b^\dagger Q_b.
\tag{1}
\]

Each coefficient of `Q_b` is `b^{-2}` times the adjoint transport of its
original nested path. The normalized kernel remains
`c_b^{6V_b} exp[-(chi_b-b^{-1/2}Q_b lambda)^T C
(chi_b-b^{-1/2}Q_b lambda)/(2c_b)]`; no term is removed.
The inherited `D_W`, covariant shifts `T_mu` and Hermitian `gamma_mu`
are given in [2]. The dagger in (1) is the real-link adjoint.

We construct an original compact gauge field for every `j>=1` and prove

\[
\inf_{\psi\ne0}
\frac{\operatorname{Re}\langle\psi,L_b\psi\rangle}{\|\psi\|^2}
\le m+\frac{2\sin^2(\pi/b)}{b^3}
\le m+\frac{2\pi^2}{b^5}.
\tag{2}
\]

At `m=0` the same vector gives a separate singular-value estimate

\[
s_{\min}(L_b)\le\frac{2\sin(\pi/b)}{b^{3/2}}
\le\frac{2\pi}{b^{5/2}}.
\tag{3}
\]

Thus the earlier `b^{-5}` all-field real-part estimate has the optimal
power. Equation (2) alone does not assert that the singular value vanishes
when its right side vanishes. Equation (3) is the independently calculated
norm bound. At zero mass the source's positive accretivity proves
invertibility, so (3) also implies
`||L_b^{-1}|| >= b^{3/2}/[2 sin(pi/b)] >= b^{5/2}/(2 pi)`.

## 1. An original compact field and its thermal seam

Use coordinates `0,...,N-1`, with direction four temporal. Put every
spatial link equal to the identity. Let

\[
u=\exp(i\pi\sigma_3/b),\qquad h=i\sigma_3.
\tag{4}
\]

At a temporal link put `u` when each of its three spatial coordinates is
zero modulo `b`, and put the identity otherwise. At every temporal seam
link, from time `N-1` to zero, multiply this assignment by `h`. All these
matrices commute. On the transverse adjoint colors `e_1,e_2`, `Ad(h)=-I`;
the original antiperiodic spin sign is also minus one. Their product is
identity. Consequently the effective temporal shift on these colors is
`Ad(u)` on the selected spatial lines and the identity elsewhere, also at
the seam. No change of spin structure has been made.

Take a unit spin vector with `gamma_4 v=v` and set `psi_x=v tensor e_1`
at all sites. This is a vector in the full original finite operator space,
with the antiperiodic seam already present in its shifts. Its squared norm
is `N^4`. The spin/color choice is solely a trial vector in that space.

All intermediate gauge links are the actual ordered products of these
fine links. At the final coarse temporal edges the product is `u^b=-I`,
with the extra commuting factor `h` at the global temporal seam. All
coarse spatial links are identity. These are admitted values of the
original hard gauge map, so this field is in an actual Haar fiber.

## 2. The exact nested mean vanishes

The native algorithm in [1] takes a site to its block root by removing
its lowest ternary digit along axes one, two, three, four, then removing
the next digit in the same order, and continuing through scale `j-1`.
At scale `q` an axis is traversed by `3^q` times its digit, using the
actual fine-edge products. Paths never leave the block and never cross
the global thermal seam.

Fix the spatial residues `y_1,y_2,y_3` in one macrocell. Let `r` be the
smallest integer in `0,...,j-1` for which all three residues are less than
`3^{r+1}`. This gives `r=0` when all residues vanish. Immediately before
the time movement at scale `q`, the spatial coordinates relative to the
root are

\[
3^{q+1}\left\lfloor\frac{y_i}{3^{q+1}}\right\rfloor,
\qquad i=1,2,3.
\tag{5}
\]

They are all zero exactly when `q>=r`. Hence the temporal path traverses
the selected line for exactly

\[
\sum_{q=r}^{j-1}3^q\,\operatorname{digit}_q(t)
=3^r\left\lfloor\frac{t}{3^r}\right\rfloor
\tag{6}
\]

steps, up to the common reversal sign of root transport. For the
transverse complex color eigenvectors of `Ad(u)`, its eigenvalues are
`exp(2 pi i/b)` and its inverse. Summing the corresponding transport over
all `b` time residues gives exactly

\[
\begin{aligned}
\sum_{t=0}^{b-1}
\exp\!\left[\frac{2\pi i}{b}
3^r\left\lfloor\frac{t}{3^r}\right\rfloor\right]
&=3^r\sum_{k=0}^{b/3^r-1}\exp(2\pi i k/(b/3^r))\\
&=0 .
\end{aligned}
\tag{7}
\]

Here `b/3^r` is an integer power of three at least three. The inverse
phase has the same zero sum. Real and imaginary parts show the result
for both real transverse colors. Equation (7) holds for each fixed
spatial residue before the spatial sum and before the unchanged factor
`b^{-2}`. Therefore

\[
Q_b\psi=0
\tag{8}
\]

in every macrocell. This proof uses the actual hierarchical paths, not
a direct straight path substituted for them.

## 3. The complete Wilson energy and operator norm

Every spatial covariant difference of the trial vector vanishes. Only
the temporal links on the selected lines contribute. There are exactly
`N (N/b)^3=N^4/b^3` of them, with the seam cancellation already accounted
for. At each such link

\[
\|({\rm Ad}(u)-I)e_1\|^2
=2-2\cos(2\pi/b)=4\sin^2(\pi/b).
\tag{9}
\]

The inherited real-part identity is

\[
\operatorname{Re}\langle\psi,L_b\psi\rangle
=m\|\psi\|^2+\frac12\sum_{\mu=1}^4\|(T_\mu-I)\psi\|^2
 +\frac{2}{b-1}\|Q_b\psi\|^2.
\tag{10}
\]

Insert (8), (9) and the exact link count in (10). The result is the
first quantity on the right of (2); the second inequality follows from
`sin x<=x` for nonnegative `x`.

For the stronger, separate calculation of the full norm at `m=0`, the
chosen spin vector has `gamma_4 v=v`. The temporal part of `D_W` is
then exactly `I-T_4^dagger` on this vector; the spatial part vanishes.
It is zero off the selected lines and equals
`v tensor (I-Ad(u)^(-1))e_1` on them. The pin in (1) vanishes by (8).
Consequently

\[
\frac{\|L_b\psi\|^2}{\|\psi\|^2}
=\frac{4\sin^2(\pi/b)}{b^3},\qquad m=0,
\tag{11}
\]

which proves (3). For arbitrary real mass the exact calculation is

\[
\frac{\|L_b\psi\|^2}{\|\psi\|^2}
=m^2+\frac{4(1+m)\sin^2(\pi/b)}{b^3}.
\tag{12}
\]

This formula explicitly prevents interpreting the zero of (2) as an
unproved singular zero. At `m=-2 sin^2(pi/b)/b^3`, the real quadratic
form has a zero direction, so no strictly positive accretivity estimate
is possible there. At more negative masses it has a negative direction.
For `b>=27` this equality mass lies inside `|m|<=1/2592`: using
`pi^2<10`, one has `2 pi^2/b^5<20/27^5<1/2592`.

## 4. Curvature and original Wilson action of the witness

Keep the original energy `E(U)=sum_p[1-tr_2(U_p)/2]` and the original
Wilson gauge weight `exp[-beta E(U)]`.

All purely spatial plaquettes are identity. Each selected temporal line
has six adjacent spatial-temporal plaquettes per time step, whose
fundamental holonomy is `u` or its inverse. The common seam factor
cancels between the two temporal edges of every such plaquette.
For `b>=3` these faces are distinct, and all other plaquettes are identity.
Hence

\[
\max_p\|I-\operatorname{Ad}(U_p)\|
=2\sin(\pi/b),\qquad
E(U)=\frac{6N^4}{b^3}\,[1-\cos(\pi/b)].
\tag{13}
\]

The original fundamental Wilson price is `1-tr(U_p)/2`; it has not been
replaced by the adjoint price. The elementary cosine inequality gives

\[
\frac{E(U)}{N^4}\le\frac{3\pi^2}{b^5}.
\tag{14}
\]

At the legitimate subsequence `b=N=3^j>=81`, even the total action obeys
`E(U)<=3 pi^2/N`. Thus a fixed, arbitrarily small plaquette-curvature
threshold or a small intensive Wilson-energy condition cannot yield a
`b^{-2}` accretivity lower bound for this native average. This is a
pointwise statement. The constructed family alone gives no lower bound
on its integrated probability and no failure of an integrated RG theorem.

## 5. Consequence for the same-history construction

The source proved the all-field positive real-part lower bound
`m+1/[8(b-1)b^4]`. Equations (2) and (13) now show why improving its power
by another all-field path-count argument is impossible. Quantitative
small-curvature hypotheses must scale with the block, or the argument
must control the complete integration without all-field accretivity.
The accompanying curvature-cap proof treats the former possibility.

The real-part obstruction neither rules out the physical continuum
theory nor closes C14, C17 or C18. It does not determine the critical
mass, a Ward sign, a physical Pfaffian sign, or a same-measure denominator
bound. No milestone or score change is requested. The checker executes
exact finite path/phase and seam identities; the uniform-in-depth
statement is the analytic argument above. No Lean proof or multi-link
Haar integration is claimed.

## Immutable sources and finite replay

1. PR #293, commit `959d2f934e23b7d6f068c6b246a52325e4cc9261`,
   `n1/research/november_nested_source_relay_20261202/README.md`, sections
   1–3, and `verify_nested.js`, function `pathToRoot`.
2. Commit `2bc49aaff6fcbe8e9540c05a3938772989327073`,
   `n1/research/stage30_20261124/wilson/fine/gap_and_locality.md`,
   equations (1), (3), (5), and
   `n1/research/stage30_20261124/wilson/exact_blocking.md`,
   equations (2), (9), (10) and section 5.

The source manifest records the exact Git blobs. Replay with
`python3 -I -B verify_sharp_native_accretivity.py --json` from this
packet directory. A separate internal AI review is recorded beside
the proof and labels its status explicitly.
