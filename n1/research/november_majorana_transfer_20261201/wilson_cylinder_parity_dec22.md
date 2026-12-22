# Strict separation of odd Wilson states in a spatial transfer

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201, Wilson–Majorana C14
and C18 at B08.5, D02, B09 and D10. Human operator Li Botao.
OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **4bb467e6556d77bee45a4892f8b6db79bfe1d170**.

## 1. Parity and temporal center flux

Take the [physical cylinder of passage §1](wilson_cylinder_passage_dec22.md),
with the three transverse periods fixed, and transfer in the long
spatial direction $x$. Write $T$ for the positive, spatially centered
transfer on singlets in this direction. Its slice has the **original**
antiperiodic time spin as one transverse sign. It is independent of
the length $L_1$. Use [the original canonical representation §§4–5](signed_pressure_dec12_inputs/source_transfer_theorem.md)
and [signed pressure §§2–4](wilson_signed_pressure_dec12.md).
Thus with $U$ the unitary fermion parity we have
$$
    Z_1=\operatorname{Tr}(U T^{L_1}),\qquad
    Z_2=\operatorname{Tr}(T^{L_1}),\qquad
    P=\mathbf1_{\{\lambda\}}(T),\qquad \lambda=\|T\|>0 .
$$
Here $T$ is positive trace class, so $P$ has finite positive rank.
We prove
$$
                      \boxed{UP=P.}                                \tag{1}
$$
No uniqueness of the largest eigenvalue will be needed.

Let $C_0$ act on this slice by multiplying all time links on a fixed
transverse time cut by the central $-1$. It is a unitary involution
commuting with $U,T$ and the gauge projection. The adjoint hops
are unchanged, the in-slice faces have even incidence, and the
convolution is invariant under simultaneous flips at both ends.
For $\varepsilon=\pm1$ we have
$$
          \operatorname{Tr}\left(\frac{1+\varepsilon C_0}{2}
                                      U T^{L_1}\right)\ge0 .          \tag{2}
$$
In fact the term with $C_0$ flips just the Wilson plaquettes in
the $x$–time planes at the two specified cut coordinates, for
every pair of remaining coordinates. Move $C_0$ into the
convolution on that transition. This description follows directly
by multiplying one of its two arguments by the center. Reading
the same changed plaquettes in **physical time** instead inserts
the flip $C_1$ of all spatial $x$ links on the specified $x$ cut,
at a single physical time transition. This commutes with the
physical transfer $T_1$ and preserves its singlets by the same
incidence and adjoint checks. Thus (2) equals the positive trace
$\operatorname{Tr}[(1+\varepsilon C_1)T_1^M/2]$. No fermion seam
or charge convention has changed in this identity.

Divide (2) by $\lambda^{L_1}$ and let $L_1$ increase. Since
$(T/\lambda)^n$ tends to $P$ in trace norm as the positive
integer $n\to\infty$, each $C_0$ sector in the top space has
at least as many even vectors as odd ones. In addition
$$
                 d=\operatorname{Tr}(UP)>0                         \tag{3}
$$
by (1) of passage and $\operatorname{Tr}P>0$. These inequalities
alone allow an odd vector.

## 2. Separating two states without a center-odd observable

Assume there is an odd unit vector $v$ in the top space of one
center sign. By (2) choose an even unit vector $u$ there of that
same sign. On two consecutive $x$ slices we construct an
insertion with transfer between its ends arbitrarily close in
operator norm to $|u\rangle\langle v|$. It is gauge invariant,
odd and **even under the temporal center flip**.

In this transfer let $Y$ denote the transverse gauge field and
$S(Y)$ the positive square root of the full slice weight
(magnetic times canonical Fock matrix). The two-slice expression
with centered insertions $A_1,A_2$ has between them the kernel
$S K S$ on invariants, with $K$ the product kinetic convolution
in the $x$ direction. The single-slice map onto Fock matrices
is bijective at fixed $Y$. Indeed in
[balanced rows (1)](wilson_joint_odd_blocks_dec14.md) the
annihilators and creators are each transformed by an invertible
matrix. The products of distinct annihilators followed by distinct
creators span the matrix algebra by the canonical relations and
the vacuum projector. Their number is the square of the Fock
dimension. The centered positive frame is obtained by unitary
conjugation. All these maps and their inverses are continuous
at fixed transverse size by $B_m\ge(1+m)1$ and finite matrix
inversion. They preserve the site action and parity and commute
with $C_0$ since only adjoint links enter the fermion matrices.

The scalar kernel $K(Y,Y')$ before gauge projection is strictly
positive with a positive minimum for the fixed transverse slice.
Insert the reciprocal product of its actual crossing plaquette
weights on this transition. This is gauge invariant. After
setting the crossing links to one on the open step it replaces
$K(Y,Y')$ by one. With all crossing links integrated the same
calculation retains the joint Gauss projection, which acts as
identity between invariant multipliers on singlets. Indeed a fixed
crossing gauge rotation of the second slice before integrating
gives exactly the same cancellation with its rotated argument.
The resulting constant kernel integrates the input gauge variables
against probability Haar and acts by identity on the Fock space.

For the Fock vacuum $|0\rangle$, choose the two centered multipliers
$$
        A_1(Y)=|u(Y)\rangle\langle0| S(Y)^{-1},\qquad
        A_2(Y')=S(Y')^{-1}|0\rangle\langle v(Y')| .
$$
Together with that scalar insertion their kernel is
$|u(Y)\rangle\langle v(Y')|$. Both multipliers intertwine the site
action because the vacuum is invariant and $u,v$ are singlets.
The spinor basis here is the rotated basis of signed pressure §3.
The two multipliers acquire the same sign under $C_0$ and the
reciprocal plaquette product is unchanged, since each crossing
time plaquette contains two flipped links or none. Their joint
parity is odd.

For rigor, use continuous representatives of $u,v$. The kernel
$S K S$ maps square integrable vectors into continuous vectors
at these finite transverse data, and $u,v$ have eigenvalue
$\lambda>0$. Approximate the continuous Grassmann coefficients
of the multipliers and the reciprocal plaquette weight uniformly
by gauge polynomials in entries and conjugates. Use site averaging
and projection onto the stated parities and center signs, all
bounded operations preserving polynomials. The resulting kernels
converge uniformly after integration of crossing links, hence
in operator norm by the finite Fock dimension and probability
Haar volume. Undo the proper spin rotation, retaining the
ordering of the two slices. This gives the required original
spacetime polynomials. Reversing $u,v$ in the construction gives
a second odd observable approaching $|v\rangle\langle u|$.
No inverse of a history Dirac operator has occurred.

## 3. Contradiction and the spin comparison

For any such fixed two polynomials let $A,B$ denote their inserted
two-slice operators, each replacing one transfer factor. The
normalized physical integral with the slabs $x$ steps apart is,
up to the fixed ordering sign,
$$
 \frac{\operatorname{Tr}(U A T^{x-1} B T^{L_1-x-1})}
      {\operatorname{Tr}(U T^{L_1})}
       \ \longrightarrow\
           \frac{\operatorname{Tr}(U A P B P)}{\lambda^2 d} .        \tag{4}
$$
The physical spin seam in the transverse time direction is already
in $T$. Place the parity seam outside both slabs. Convergence is
uniform for $x$ in the interior translation interval of
[odd observables (1)](wilson_cylinder_odd_dec22.md) by the same
trace norm convergence and (3). That result makes the right side
zero. Taking the two operator approximations of §2 in this finite
rank trace would give $\langle u,Uu\rangle=0$. The left side of
this equality is one. This proves (1).

Let $\lambda_{\rm o}$ be the norm of $T$ on its odd subspace and
$q=\lambda_{\rm o}/\lambda<1$. At fixed transverse data, for every
$L_1\ge8$,
$$
 \boxed{\displaystyle
  0\le1-\frac{Z_1}{Z_2}
   =\frac{2\operatorname{Tr}[(1-U)T^{L_1}/2]}{\operatorname{Tr}T^{L_1}}
   \le 2\frac{\operatorname{Tr}T}{\lambda} q^{L_1-1}.}               \tag{5}
$$
This holds uniformly for $m$ and $\beta$ in compact subsets of
$(-1,\infty)$ and $[4,\infty)$ respectively. On such sets $T$ is
continuous in trace norm. The multiplication factors are continuous
in supremum norm on the fixed compact slice. For the convolution
use the factorial majorant on the products of Bessel eigenvalues
from [analytic evaluation §3](wilson_thermal_path_dec20.md).
The projections onto singlets and parity are independent of the
parameters. Thus the maximum of $q$ is strictly below one and
$\operatorname{Tr}T/\lambda$ has finite maximum.

All three fixed transverse sizes can subsequently increase. The
argument supplies no aspect-ratio bound from (5) at equal sides.
In particular it does not exclude many subleading odd states close
to the leading energy as the transverse periods increase.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
