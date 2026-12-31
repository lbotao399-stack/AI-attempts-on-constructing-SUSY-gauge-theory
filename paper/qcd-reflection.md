# Why the Wilson partition function is positive

[November Lemma 97.1](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf#page=768) · [Array inequality (103.6)](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf#page=822) · [Original proof check](check_qcd.py) · [The adjoint problem](reflection.md)

For Wilson–Dirac quarks, link reflection gives a positive form **before**
division by the vacuum integral. A checkerboard of insertions then gives
a lower bound on that integral. Both arguments use the nearest-neighbor
matrix. For the adjoint gluino the nearest-neighbor matrix is inside
the sign function.

## The two seams have opposite signs

Use the [QCD regulator](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Finite/Core.lean#L22-L51)
on the four-dimensional torus of even side $c\ge4$. Links are in the
defining representation of SU(3). A forward shift $T_\mu$ transports by
the link and changes sign across the antiperiodic seam. For a Euclidean
Dirac matrix $\gamma_\mu$ write $P_\mu^\pm=(1\pm\gamma_\mu)/2$.
In (97.1)–(97.3) each Dirac flavor $i$ has real mass $u_i$ and matrix

$$
 D_W+u_i=(4+u_i)1-
 \sum_{\substack{\mu=0,\ldots,3\\\text{axes}}}
 (P_\mu^-T_\mu+P_\mu^+T_\mu^\dagger).
$$

The density $f_N$ multiplies the Wilson weight by the product of
$\exp[-\bar\psi_i(D_W+u_i)\psi_i]$ over flavors. $J_c$ integrates
the coefficient of the top monomial in **paired** order $\psi\bar\psi$
against probability Haar measure on the links. Thus
$Z=J_c(f_N)$ contains one determinant per flavor.

Take a link reflection in direction $\mu$. The insertion $X$ must be
gauge invariant and use only sites and internal links of one half.
Choose signs of both $\psi$ and $\bar\psi$ so that the seam lies on the
far cut. Each pair in the top monomial gains the square of the sign.
The insertion changes with the fields. The crossing links are disjoint
since the half-width is at least two. At fixed crossing links use
independent endpoint gauge changes to make each crossing link one.
Haar invariance leaves the other integrations unchanged and the
crossing links then integrate to one.

Let $x$ be a positive boundary site and $y$ its reflection. In a spin
basis diagonalizing $\gamma_\mu$, a component of eigenvalue $s=\pm1$
obeys the [order-reversing antilinear reflection](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/RP/Sky.lean#L66-L70)

$$
 \Theta\psi_{x,s}=-s\bar\psi_{y,s},\qquad
 \Theta\bar\psi_{x,s}=-s\psi_{y,s}.
$$

Suppress color, flavor and multiplicities in each eigenspace. The
minus sign in the Gaussian exponent cancels the minus sign in the
hopping matrix. The two [crossing terms](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/RP/Cross.lean#L121-L130)
are therefore

$$
\begin{aligned}
 \text{near}\quad
 \bar\psi_{y,-}\psi_{x,-}+\bar\psi_{x,+}\psi_{y,+}
 &= (\Theta\psi_{x,-})\psi_{x,-}
   +(\Theta\bar\psi_{x,+})\bar\psi_{x,+},\\
 \text{far}\quad
 -\bar\psi_{x,-}\psi_{y,-}-\bar\psi_{y,+}\psi_{x,+}
 &= (\Theta\bar\psi_{x,-})\bar\psi_{x,-}
   +(\Theta\psi_{x,+})\psi_{x,+}.
\end{aligned}
$$

The far signs are exactly the antiperiodic signs. Each such exponential
is $1+(\Theta\eta)\eta$ for its odd linear generator $\eta$. Order
reversal gives

$$
 (\Theta\eta)\eta(\Theta\zeta)\zeta
   =(\Theta\zeta)(\Theta\eta)\eta\zeta
   =\Theta(\eta\zeta)\eta\zeta .
$$

Each real mass contributes an even factor in the interior and its
reflected copy. For every positive-side polynomial $Y$ the full
paired Berezin integral of $\Theta(Y)Y$ equals
$|\operatorname{Ber}_{+}Y|^2$ by [complementarity](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/RP/Sky.lean#L125-L129).
Parity cross terms vanish. No evenness restriction on $X$ is needed.

For tangential links $A,B$ at opposite ends of a crossing plaquette,
$\operatorname{Re}\operatorname{tr}(AB^\dagger)$ is the real
Hilbert–Schmidt inner product. At $\beta\ge0$ the exponential of
$\beta/3$ times this kernel is positive semidefinite by its series of
tensor powers. The product over crossing plaquettes has the same
property. Absorbing all interior factors into $Y$ and integrating both
halves gives [raw positivity](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Finite/Squares.lean#L57-L77)
and [Cauchy–Schwarz](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Finite/Squares.lean#L92-L108),

$$
\begin{aligned}
 0&\le J_c(f_N\Theta(X)X),\\
 |J_c(f_N\Theta(X)Y)|^2
 &\le J_c(f_N\Theta(X)X)\,J_c(f_N\Theta(Y)Y).
\end{aligned}
$$

**Bounded Borel coefficients.** The [Lean support condition](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/RP/Floor.lean#L18-L24)
uses continuous coefficients. Here is the extra argument for the class
in §103.5. Take the Euclidean norm of the finitely many Grassmann
coefficients, then the $L^2$ norm on the internal links with product
Haar measure. The reflected pairing is bounded by
$C\|X\|_2\|Y\|_2$ by finite dimensionality, boundedness of the density
on the compact link space and Cauchy–Schwarz. Reflection preserves Haar
measure. Approximate the coefficients in $L^2$ by continuous functions
of these same links. Average each approximant over site gauge
transformations. This projection preserves continuity and internal
support. It contracts the norm since the action on exterior powers is
unitary and preserves Haar measure. It fixes the given invariant
insertion. The two inequalities pass to the limit. The constant here
may depend on the cutoff.

## A lower bound that does not divide by $Z$

On each site fill all spin and color pairs for every flavor in a
chosen subset $I$. Use only the even monomial made of the ordered
pairs. It is gauge invariant since the barred and unbarred determinants
cancel. Reflection in the diagonal spin basis sends each pair to the
corresponding pair, with sign $s^2=1$. Its seam signs also cancel.

Write $X$ for the product of these fillings over the black sites
of the parity checkerboard. Let $X_{\rm all}$ use all sites. In the
[raw array inequality](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Finite/Chess.lean#L213-L240),
the two tiles are the site filling and $1$. Each occurs on exactly
$c^4/2$ sites since any one step exchanges the colors. Thus

$$
 |J_c(f_N X)|^2\le |J_c(f_N X_{\rm all})|\, Z .
$$

Indeed, divide each tile by the $c^4$-th root of the absolute integral
of its constant array, plus a positive $\varepsilon$. Maximize the
absolute integral over all assignments. If its maximum is positive,
Cauchy–Schwarz forces both reflected duplicates of a maximizing array
to maximize as well. In one direction take a longest constant run of
slices among all maximizers. If it occupies at most half the circle,
duplicate the half beginning with this run across its first face.
This gives a run at least twice as long. Otherwise duplicate a half
inside the run. The resulting slices are identical. Repeat in the
other directions, preserving the previous equalities. A constant
array has rescaled integral of modulus at most one. Taking
$\varepsilon$ down to zero allows vanishing tile integrals.

Filling a paired variable deletes its row and column from the
determinant. In the Gaussian expansion all terms using the filled
variable vanish. The others give the [complementary principal minor](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Finite/Minors.lean#L47-L72)
with positive sign since whole pairs commute. Every Wilson hop
touches a black site. Each unfilled white site in the selected
flavors therefore contributes $(4+u_i)^{12}$ from four spins and
three colors.

Denote by $Z_{I^c}$ the same partition function with only the
remaining flavors. The other determinants retain the same links.
Then

$$
 J_c(f_N X_{\rm all})=Z_{I^c},\qquad
 J_c(f_N X)=Z_{I^c}
 \prod_{\substack{i\in I\\\text{filled flavors}}}
 (4+u_i)^{6c^4}.
$$

For $I$ the full set, $Z_{I^c}=Z_{\rm gauge}>0$. Cancel **only**
this strictly positive pure gauge integral. The result is

$$
 \boxed{\displaystyle
 Z\ge Z_{\rm gauge}
 \prod_{\substack{i=1,\ldots,n_F\\\text{flavors}}}
 (4+u_i)^{12c^4}.}
$$

Two source proofs reach this inequality. [Direct saturation](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Finite/Strict.lean#L101-L139)
uses the preceding minor. [The second proof](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/TorusPCAC/Finite/CheckerPressure.lean#L29-L111)
adds $t^{-1}$ to each diagonal entry on the selected sites and
multiplies each such row by $t>0$. At $t=0$ these rows are identity
rows. Continuity of the determinant on the compact link space gives
the same minor after integration.

## What happens at mass $-4$?

The displayed bound becomes zero. The following extension uses the
array inequality with the **subset** $I=\{i:u_i\ne-4\}$. The source
strict-positivity theorems take every $u_i\ne-4$.

First, at identity links the momenta on each axis are
$p_\mu=(2j_\mu+1)\pi/c$ with $j_\mu=0,\ldots,c-1$. For a real mass
$u$ the squared singular value on a momentum block is

$$
 \left(u+4-\sum_{\substack{\mu=0,\ldots,3\\\text{axes}}}\cos p_\mu\right)^2
 +\sum_{\substack{\mu=0,\ldots,3\\\text{axes}}}\sin^2 p_\mu>0 .
$$

For even $c$, no odd integer is divisible by $c$. At six equal
masses the determinant is real by $J_5$-Hermiticity and its sixth
power is nonnegative. Continuity and positive Haar mass of a
neighborhood of identity give $Z>0$ for all real $\beta$ in that
case, including $c=2$, as in Lemma 97.1.

For an arbitrary number of flavors at $-4$, one needs a sign for a
**single** determinant. Here $J_5$ is the chirality matrix in (97.1).
The Hermitian matrix $J_5(D_W-4)$ has zero diagonal blocks in the
two site colors. With $B$ its black-to-white block and
$d=12c^4/2$ the number of spin-color slots on either sublattice,

$$
 \det(D_W-4)=
 \det\begin{pmatrix}0&B^\dagger\\ B&0\end{pmatrix}
 =(-1)^d\det(B^\dagger B)=|\det B|^2 .
$$

Indeed $\det J_5=1$ and $d$ is even. This nonnegative determinant
is positive at identity links by the preceding calculation. Therefore
$Z_{I^c}>0$ even when the number of remaining flavors is odd.
Returning to the squared inequality proves, for $\beta\ge0$ and
even $c\ge4$,

$$
 Z\ge Z_{I^c}\!
 \prod_{\substack{i\in I\\\text{filled flavors}}}
 (4+u_i)^{12c^4}>0 .
$$

This gives no fixed-link sign for a general collection of unequal
masses. The exponent counts **fine** sites. At scale ratio $L$ and
depth $k$, $c=L^k R$ gives $c^4=L^{4k}R^4$. A bound with a loss
of order $c^4$ in the logarithm does not yield the required
[rate per coarse site](selection.md) after the vacuum constants
have been removed.

## What survives on the white sites for the gluino?

At identity links take an even gluino period $N\ge4$. Move every
antiperiodic cut to the end of its axis by site signs. This preserves
the zero pattern. For allowed momenta $p$ the [massless overlap
operator](../formal/overlay/Paper/Step02.lean#L45-L53) has spin trace
per color

$$
 \operatorname{tr}_{\rm spin} D(p)=2+
 \frac{2\left(3-\sum_{\substack{\mu=0,\ldots,3\\\text{axes}}}\cos p_\mu\right)}
 {\sqrt{\left(3-\sum_{\substack{\mu=0,\ldots,3\\\text{axes}}}\cos p_\mu\right)^2+
 \sum_{\substack{\mu=0,\ldots,3\\\text{axes}}}\sin^2 p_\mu}} .
$$

Indeed $H_W^2$ is the scalar under the radical, and the part linear
in the Dirac matrices has zero trace. Multiplying a wave by the
checkerboard sign adds $\pi$ on all four axes. Its restriction to
the white sites is therefore an eigenvector of the restricted spin
trace, with eigenvalue the mean of the two traces. If all white-to-white
entries between distinct sites vanished, this eigenvalue would be
constant by translation invariance.

Put $\theta=\pi/N$. Compare $(\theta,\theta,\theta,\theta)$ with
$(\theta,\theta,\pi-\theta,\pi-\theta)$. The sum of the squared
sines is $4\sin^2\theta$ for both. As a function of the sum $r$ of
the cosines the mean trace is

$$
 2+\frac{3+r}{\sqrt{(3+r)^2+4\sin^2\theta}}+
   \frac{3-r}{\sqrt{(3-r)^2+4\sin^2\theta}} .
$$

Its derivative for $r>0$ is

$$
 4\sin^2\theta\left[
 \frac{1}{((3+r)^2+4\sin^2\theta)^{3/2}}-
 \frac{1}{((3-r)^2+4\sin^2\theta)^{3/2}}\right]<0 .
$$

The values at $4\cos\theta$ and $0$ differ. Some off-site white
block survives. Multiplication by the invertible onsite matrix $C$
preserves that block in $CD$. Filling the black gluinos therefore
leaves a Pfaffian with couplings between white sites, even in the free
field. The [two-plane test](check_reflection.py) checks the symbol
and the strict inequality at periods four and six.

## What the two kernels checked

At the [QCD pin](qcd.md#what-was-replayed) the two endpoint files
import 78 original modules in total. The [isolated build](source_replay.py)
checks all 1,506 distinct public theorem declarations, including
generated theorems. Six repeated copies have identical types,
universe parameters and proofs. The sorted list has SHA-256
**d1cd01b2752c8b8b975cac99863da867a04b0bc34a5fbc85a6f87baefa624a21**.

Lean replayed 54,843 declarations from 1,806 modules with just
**propext**, **Classical.choice** and **Quot.sound**. The export
contained 380,707,555 bytes with SHA-256
**ff57bf2d3d6b177af2821128c7fe7b9fab94a98ebe27538d4db7a306662c08db**.
The independent con-ron kernel accepted all 53,408 records in verified
mode. The Borel extension, the results at $-4$ and the
white-site calculation are additional written arguments. This run does not
check the continuum six-flavor theorem or [Step 5](reflection.md).

Use the [same directories as for the fit](qcd.md#what-was-replayed).

```sh
python3 -I -B paper/check_qcd.py "$work/qcd" "$work" "$exporter" "$checker" --finite
```
