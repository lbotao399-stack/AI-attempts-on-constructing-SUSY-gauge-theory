# The complete Wilson equation inside the original clover source

1 December 2026, Asia/Shanghai. Human operator: Li Botao.
Calculation: ChatGPT, GPT-6 Astra Pro, `/root/signed_source`.
Issue 149, task cliff40-15, original Wilson–Majorana B08.3.
Input: `2168fa69d7deaceaffd9c669cf2d49ea534cd650`.
The direction was discussed with `/root` and `/root/same_mass`;
their subsequent overlap calculation and review are separate.

The result is an exact, spatially summed, physical source identity.
It reorganizes both transported-curvature and Clifford terms of the
earlier product formula into a single complete insertion. The original
equation-of-motion contact is explicit. The identity does not estimate
the insertion in units of the physical current. No endpoint sign or
completion credit is claimed here.

## 1. Original fields, shifts, and full source

Use the original adjoint Wilson operator, full four-leaf clover and
complete spinor source from [the pinned source calculation][tilted]:

\[
\begin{aligned}
D_W&=m+4-\frac12\sum_{\mu=0}^3
 [(I-\gamma_\mu)T_\mu+(I+\gamma_\mu)T_\mu^\dagger],\\
\chi(x)&=\sum_j\gamma(F^j(x))\lambda^j(x)
         =\chi^E(x)+\chi^B(x),\\
\gamma(F^j)&=\frac12\sum_{\rho,\sigma}
                    \gamma^{\rho\sigma}F_{\rho\sigma}^j,\\
\gamma(F^j)\gamma_0
&=-\gamma_0\left[
  \sum_i\gamma_0\gamma_iF_{0i}^j
 -\sum_{i<\ell}\gamma_i\gamma_\ell F_{i\ell}^j\right].
\end{aligned}
\tag{1}
\]

Here `T_mu` transports from `x+mu` to `x`. Its action on curvature
has periodic gauge continuation. Its action on the gluino has the
original antiperiodic temporal continuation. All sums over spatial
sites in this note are on a complete original time sheet; no spatial
momentum is discarded from any propagator or gauge integral. The
ordinary source itself is the original spatial sum.

The following exact identity holds for every field configuration and
every Grassmann spinor. In its last two lines every field and transported
field is based at `x=(t,boldsymbol x)`:

\[
\begin{aligned}
&\sum_{\mathbf x,j}\gamma(F^j(x))(D_W\lambda)^j(x)\\
={}&(1+m)\sum_{\mathbf x}\chi(t,\mathbf x)
 -\frac12\sum_{\mathbf x}
       [\chi(t+1,\mathbf x)+\chi(t-1,\mathbf x)]\\
&-\frac{\gamma_0}{2}\sum_{\mathbf x}
 \left[(\chi^E-\chi^B)(t+1,\mathbf x)
       -(\chi^E-\chi^B)(t-1,\mathbf x)\right]\\
&+\frac12\sum_{\mathbf x,j}\left[
 \gamma((T_0F-F)^j)(I-\gamma_0)(T_0\lambda)^j
 +\gamma((T_0^\dagger F-F)^j)(I+\gamma_0)
                         (T_0^\dagger\lambda)^j\right]\\
&-\frac12\sum_{\mathbf x,i,j}\left[
 \gamma((T_i^\dagger F-F)^j)(I-\gamma_i)
 +\gamma((T_iF-F)^j)(I+\gamma_i)\right]\lambda^j.
\end{aligned}
\tag{2}
\]

In particular the complete insertion is the sum of the last two
lines of (2), with the displayed opposite signs. Neither line is
replaced by a curvature norm or by a single classical force.

For the temporal part, use the first Clifford identity in (1) and
the exact transported product
`chi(x+mu)=sum_j gamma((T_mu F)^j)(T_mu lambda)^j`.
Subtract and add the transported curvature in each forward and
backward Wilson hop. This gives the two full source values and the
two temporal terms in (2). For the spatial part, sum the full spatial
sheet and move each unitary adjoint shift onto its curvature coefficient:

\[
\begin{aligned}
\sum_{\mathbf x,j}\gamma(F^j)(I-\gamma_i)(T_i\lambda)^j
 &=\sum_{\mathbf x,j}\gamma((T_i^\dagger F)^j)
                         (I-\gamma_i)\lambda^j,\\
\sum_{\mathbf x,j}\gamma(F^j)(I+\gamma_i)
                           (T_i^\dagger\lambda)^j
 &=\sum_{\mathbf x,j}\gamma((T_iF)^j)
                         (I+\gamma_i)\lambda^j.
\end{aligned}
\tag{3}
\]

The parts without transported-curvature differences subtract exactly
`3 chi` from the original `(m+4)chi`. All three spatial Clifford
matrices remain on the right of their curvature matrices. These exact
orderings absorb the standalone Clifford commutator of the earlier
product formula; that term has not been set to zero.

Equation (2) is also valid across the actual temporal seam with the
stated antiperiodic convention. Conjugating it by `e^{kx_0}` or by
`e^{-kx_0}` multiplies each original hop by its exact endpoint-weight
ratio. The seam ratio is consequently retained, including the factor
containing `e^{kN}`. No replacement by a uniform circular tilt is made.

## 2. Full Pfaffian contact and the disjoint physical recurrence

The original Majorana quadratic form is `C D_W`. With the fixed
Berezin orientation of the source theorem, the exact undivided
source identity is

\[
\begin{aligned}
&\int d\lambda\,
 e^{-\lambda^T C D_W\lambda/2}
 \sum_j\gamma(F^j(x))(D_W\lambda)^j(x)\chi(y)^T\\
&\qquad=\operatorname{Pf}(C D_W)\,\delta_{xy}
 \sum_j\gamma(F^j(x))C^{-1}\gamma(F^j(y))^T.
\end{aligned}
\tag{4}
\]

On the invertible chart this is `D_W D_W^{-1}=I` inside the complete
Majorana covariance. After multiplying by the Pfaffian, both sides
are polynomials in every matrix entry and the identity extends across
all singular charts. Thus no determinant or Pfaffian division is used
to delete a saturated source sector. Multiplication by the original
Wilson weight and integration over all compact links preserves (4).
Further Grassmann sources give their full Berezin derivative contacts;
the right side is zero only when the original insertion contains no
gluino at `x`. The displayed two-source contact is the case used below.

The source clover has gauge support on adjacent faces, but its gluino
is on its original sheet. At the original disjoint separation
`t=N/3`, `3|N`, `N>=36`, the contact in (4) is therefore zero. Combining
(2) with `gamma_0(chi^E-chi^B)=2gamma_0 chi^E-gamma_0 chi` gives

\[
\begin{aligned}
2\partial_0^c\sum_{\mathbf x}\gamma_0\chi^E(t,\mathbf x)
={}&(1+m)\sum_{\mathbf x}\chi(t,\mathbf x)
 -\frac12\sum_{\mathbf x}
       [\chi(t+1,\mathbf x)+\chi(t-1,\mathbf x)]
 +\gamma_0\partial_0^c\sum_{\mathbf x}\chi(t,\mathbf x)\\
&+\frac12\sum_{\mathbf x,j}\left[
 \gamma((T_0F-F)^j)(I-\gamma_0)(T_0\lambda)^j
 +\gamma((T_0^\dagger F-F)^j)(I+\gamma_0)
                         (T_0^\dagger\lambda)^j\right]\\
&-\frac12\sum_{\mathbf x,i,j}\left[
 \gamma((T_i^\dagger F-F)^j)(I-\gamma_i)
 +\gamma((T_iF-F)^j)(I+\gamma_i)\right]\lambda^j
 -\sum_{\mathbf x,j}\gamma(F^j)(D_W\lambda)^j.
\end{aligned}
\tag{5}
\]

The final term in (5) is retained before inserting the source.
Equation (4), rather than a fieldwise equation setting `D_W lambda=0`,
is the reason it vanishes in the disjoint original two-point readout.

Contract (5) with the complete original probe and apply its two
original spinor trace functionals. The exact current terms in the
first readout are

\[
2\tau_1=(1+m)c_1
 -\frac{c_1(t+1)+c_1(t-1)}2+\partial_0^c c_2
 +\text{the first original contraction of the last two insertion lines of (2)},
\tag{6}
\]

and the exact current terms in the second readout are

\[
2\tau_2=(1+m)c_2
 -\frac{c_2(t+1)+c_2(t-1)}2+\partial_0^c c_1
 +\text{the second original contraction of the last two insertion lines of (2)}.
\tag{7}
\]

Both contractions include the original partition and complete probe
normalization. They preserve both temporal arcs and, when multiplied
to form the original numerator or determinant, both independent gauge
histories. Equations (6)–(7) require no inverse transfer, no inverse
energy gap and no change of source plane. The electric source in its
canonical transfer representation retains both half-clovers, both
coherent orderings, the full density derivative and all cubic contacts:
the calculation was made in the original fine-field integral before
that exact representation is taken.

The companion [same-mass calculation](../mass/complete_current_recurrence_and_determinant.md)
uses these exact current terms and keeps both insertion contractions.

## 3. A force-only reduction fails already in the linear source coefficient

An exact gauge Schwinger–Dyson calculation could still be useful, but
it must retain the additional differentiated sources. In particular,
the full insertion in (2) is not a local combination consisting only
of the Wilson gauge force, the Wilson gluino equation, and terms of
gauge-field degree at least two. The following coefficient test is at
zero total spatial source momentum and keeps all four spinor columns.

Use the axial shell notation already present in the pinned
[positive-endpoint calculation][frequency]. At first gauge-field
order put one transverse gauge potential in direction two, with
spatial momentum in direction one. Fix the same adjoint color for
this infinitesimal gauge wave and the test gluino coefficient, so
their adjoint commutator is zero at the relevant order. This tests
one coefficient of the complete polynomial identity; it changes
no field integration or physical color space. Choose

\[
s=\frac\pi3,\quad \cos s=\frac12,\qquad
u=1-\cos s=\frac12,\qquad r=\sin s=\frac{\sqrt3}{2},
\qquad e^{E_{\rm g}}=\frac{3+\sqrt5}{2},\qquad
\cosh E_{\rm g}=\frac32,\quad e=\sinh E_{\rm g}=\frac{\sqrt5}{2}.
\tag{8}
\]

The four-leaf clover coefficients are exactly `F_02=e` and `F_12=ir`
times the same infinitesimal color coefficient. The gauge-linear,
fermion-degree-zero coefficient of the Wilson gauge force is zero because
`2u-2(cosh E_g-1)=0`. Its central clover divergence nevertheless has
coefficient `-e^2+r^2=-1/2=-2u^2`. The spatial character is periodic
on every original period divisible by six, including `N=36`.

Give the gluino the opposite spatial momentum, so the complete source
has zero total spatial momentum. For any `0<=m<=1/2592`, retain

\[
A=1+m+u,\quad
\cosh E_{\rm f}=\frac{1+A^2+r^2}{2A},\quad
h=\sinh E_{\rm f},\quad w=A-\cosh E_{\rm f},\quad
h^2=w^2+r^2.
\tag{9}
\]

All four columns of `wI-h gamma_0+ir gamma_1` satisfy the free Wilson
equation since

\[
(wI+h\gamma_0-ir\gamma_1)
(wI-h\gamma_0+ir\gamma_1)=0.
\tag{10}
\]

The original full clover blade and its electric-minus-magnetic blade
are respectively `e gamma_0 gamma_2+ir gamma_1 gamma_2` and
`e gamma_0 gamma_2-ir gamma_1 gamma_2`. The complete insertion in (2)
on these columns equals

\[
\begin{aligned}
&-\bigl(e\gamma_0\gamma_2+ir\gamma_1\gamma_2\bigr)
 \left[(1+m-\cosh(E_{\rm f}+E_{\rm g}))I
                 +\gamma_0\sinh(E_{\rm f}+E_{\rm g})\right]
 (wI-h\gamma_0+ir\gamma_1).
\end{aligned}
\tag{11}
\]

It is nonzero on every mass in that cap. Indeed the first matrix
squares to `-I/2` and is invertible. The two eigenvalues of the middle
matrix are `1+m-exp(±(E_f+E_g))`; they are nonzero because
`exp(E_f+E_g)>2>1+1/2592`. The final matrix is nonzero.
At the admitted mass `m=0`, the complete values are

\[
\cosh E_{\rm f}=\frac43,\quad h=\frac{\sqrt7}3,\quad
w=\frac16,\qquad
\operatorname{Tr}\bigl[(\text{matrix in (11)})^\dagger
                       (\text{matrix in (11)})\bigr]
=\frac{574}{9}+\frac{32\sqrt{35}}3>0.
\tag{12}
\]

The signed force and gluino equations vanish at first gauge order,
whereas (11) does not. Any purported local polynomial reduction of
the stated form would therefore have zero left side at this order,
contradicting (11). More precisely the tested insertion has fermion
degree one. The fermionic contribution to the gauge force has degree
two and cannot contribute to that coefficient with polynomial
Grassmann coefficients; it has not been dropped from an integrated
Ward identity. Plane characters here test a local coefficient
identity: no physical interacting eigenvalue, finite-torus state,
or Haar integral is assigned this value. The temporal exponential can
be prescribed on any fixed interior slab and extended periodically
outside it, leaving the original seam in place. Equivalently, the
displayed plane characters test the complexified local coefficient
identity; a polynomial identity on all real link and Grassmann
coefficients would extend there. The result does not exclude an integrated identity
with the full differentiated source terms, nor a low-energy estimate
for those terms.

## 4. The weighted derivative bound does not commute with interior integration

There is a second precise issue in applying a conditional weighted
polynomial inequality to this physical problem. Write a single SU(2)
link as `U=q_0 I+i sum_j q_j sigma_j`, with `sum_j q_j^2=1`, including
`j=0` in that last sum. Use the original left generator
`U -> exp(-i eta sigma_1/2) U`. It has `D_1 q_1=-q_0/2`.
For `a>0` the exact normalized Haar integral is

\[
Z(a)=\int_{SU(2)}e^{a q_0}\,dU
 =\sum_{k=0}^{\infty}\frac{a^{2k}}{4^k k!(k+1)!}
 =\frac{2I_1(a)}a,\qquad Z'(a)>0.
\tag{13}
\]

The last notation is the modified Bessel function specified by the
displayed convergent power series. Haar symmetry under `q_1 -> -q_1`
and the complete degree-one polynomial `q_1+epsilon` give, for every
`epsilon>0`,

\[
\begin{aligned}
\int e^{a q_0}(q_1+\epsilon)\,dU&=\epsilon Z(a)\ne0,\\
\int e^{a q_0}D_1(q_1+\epsilon)\,dU&=-\frac12Z'(a),\\
\frac{\left|\int e^{a q_0}D_1(q_1+\epsilon)\,dU\right|^2}
     {\left|\int e^{a q_0}(q_1+\epsilon)\,dU\right|^2}
 &=\frac{Z'(a)^2}{4\epsilon^2 Z(a)^2}\longrightarrow+\infty
 \quad(\epsilon\downarrow0).
\end{aligned}
\tag{14}
\]

This does not contradict a weighted L2 inequality bounding the
integral of the derivative square by the integral of the original
square. It excludes passing that inequality through an interior
amplitude integration to bound the square of the integrated derivative
by the square of the integrated amplitude, even at degree one and
with a nonzero integrated amplitude. The physical current norm sews
two complete independently integrated histories. A conditional
derivative estimate is therefore applicable at its denominator only
after the exact location of the differentiated amplitude in that
sewing has been proved. Equation (14) is a conditional averaging
counterexample; it asserts no zero, sign, or value of the physical
Ward numerator or determinant. It adds no executable check group.

## 5. What the new identity leaves to prove

The complete current terms in (6)–(7) can now be analyzed together.
The remaining inputs are the two signed physical contractions of the
explicit insertion, at the same mass and original current scale.
Neither a small unweighted curvature moment nor the leading frequency
limit estimates them. Applying a weighted polynomial derivative
inequality additionally requires an exact representation of the
physical positive square and proof that the derivative acts on its
same complete amplitude. The signed full Pfaffian polynomial is not
by itself such a square.

`verify_inside_clover_wilson_identity.py` checks the complete 8 by 192
matrix identity on the inherited noncommuting rational SU(2) fixture,
with every clover leaf, color and spinor output, the original temporal
seam and both exact exponential conjugations. Deleting either the
temporal or spatial transported-curvature line is detected. A complete
eight-variable Pfaffian polynomial also checks the exact coincident
contact, the disjoint contact, and a singular chart with nonzero source
cofactors and zero source-free Pfaffian. A separate exact group verifies
the full four-spinor force-reduction test
(8)–(12). These finite calculations supplement the all-field algebra
above; they do not compute the missing physical contractions.

[tilted]: ../../b08_bv_physical_margin_20261201/signed/complete_tilted_coercivity_and_clover_contacts.md
[frequency]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/positive_endpoint_frequency.md
