# Reading the local logarithm from the entire physical polynomial

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap B08.5 and D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 25 December 2026 UTC.
Use [trajectory §§1–3](overlap_occupied_trajectory_dec24.md),
blob **861e6c03a5bd8857304e336f339076d1115f7b58**,
and [readings §1](overlap_occupied_readings_dec24.md),
blob **a92a78a081cec9d934485e182e62f6b4763a7286**.
Keep the same Wilsonian output used to fit **both**
kinetic terms. We identify its local fermion
coordinates, including which mass insertion tests them.

## 1. Before and after the gauge integral

At depth $N$ keep the positive exponent
$\lambda^T C D_m\lambda/2$, $D_m=m+(1-m)D$.
Write $Z_{1,m}$ for the original polynomial in
a left source at fixed fine links. For a held level
$s$ and its auxiliary history let
$$
  B_s=(e^{z_s/2}S_s)\cdots(e^{z_{N-1}/2}S_{N-1}),\qquad B_N=1,
  \qquad \eta'=(1-m)^{-1/2}B_s^T\eta .
$$
Use the actual columns and real fits of
[integrand §1](overlap_occupied_integrand_dec24.md).
The square root takes value one at zero.
Undoing the known external leg factors in
[words (4)](overlap_occupied_words_dec24.md),
blob **72170af7001bbbb355ebe1409d7f09eb4df5b1f1**,
gives the following polynomial identity at the
**same** links:
$$
 e^{-(\eta')^TC^{-1}\eta'/2} Z_{1,m}(\eta')
     =\Phi(e^{-X^TCm X/2}\Psi;B_s^T\eta).                            \tag{1}
$$
Thus a perturbation by the original bare mass
in the local integration is exactly the exponential
of
$$
 -\tfrac12 X^TCm X
  =m\sum_{\substack{o,j\\\mathrm{sites\ and\ adjoint\ colors}}}
       (X_{+,1}X_{+,2}-X_{-,1}X_{-,2})(o,j).                       \tag{2}
$$
Indeed $C=-J_{\rm spin}\Gamma$, with upper right
entry one in each ordered spin pair of $J_{\rm spin}$.
Here the two indices after the chirality denote
the ordered Weyl coordinates. In particular the
two signs in the positive pair identity
[square (1)](overlap_division_square_dec24.md)
are the signs of the **same scalar perturbation**.

Before the rectangular substitution this centered
description is reversible. Multiply the centered
polynomial by the contact exponential **after**
replacing its argument by $\sqrt{1-m}$ times the
physical source. Take signed complementary
coefficients to recover the density. This uses all
orders. In the presence of separately measured
tags, make the replacement in the auxiliary
argument only when undoing its dilation. For
example at a microscopic source $\zeta$ plus
$\eta'$ one has exactly
$$
 \begin{aligned}
 e^{-(\eta')^TC^{-1}\eta'/2} Z_{1,m}(\zeta+\eta')
   =e^{\zeta^TC^{-1}\zeta/2+\zeta^TC^{-1}\eta'}
      \Phi(e^{-X^TCm X/2}\Psi;
                           \sqrt{1-m}\,\zeta+B_s^T\eta).
 \end{aligned}                                                       \tag{3}
$$
All mixed contacts survive with the indicated
order of the odd variables. No contraction across
different gauge draws is used. The rectangular
substitution is an integration step and need
not be invertible.

Integrate (1) against the original gauge weight,
the full finer Haar measures and the auxiliary
likelihoods including their normalizers, clipping,
choice and repair laws, holding the output links
$U$ and the specified output data as in readings
(2). Denote the resulting ket by $\mathcal H_s(U;m)$
using the unitary $\Phi^{-1}$ at that level. The
unmarked wave and gauge parameters are held fixed.
For a test ket $\xi$ its pairing is obtained by
summing the coefficients of the left side of
(1) against the conjugate coefficients of
$\Phi(\xi;\eta)$ **inside** the integral. This is
readings (2) with exactly the truncated history
and argument (1). At $\xi=\Omega_+$ only the
empty word survives. Integrating the remaining
output variables successively then gives the
original partition, or with (3) the original
measured polynomial. This includes configurations
with zero vacuum and nonzero higher coefficients.

## 2. The complete local action

On the weak output chart about identity take
$H=P_M(U)$ with the stationary width at $s$.
Use the exterior algebra on
$\ker H\oplus\overline{\operatorname{ran} H}$.
Its evaluation on $\Psi_H$ sends the particle
and hole at coordinate $i$ to
$a^\dagger((1-H)e_i)$ and $a(H e_i)$.
Denote the resulting linear map to kets by
$\mathcal E_H$. In an orthonormal basis adapted
to $H$ it fills any subset of the empty orbitals
and removes any subset of the filled ones.
The resulting wedges are orthonormal and exhaust
the basis. In particular $\mathcal E_H$ is
unitary, including at changed rank.

The complete positive-degree local logarithm is
$$
 \boxed{\displaystyle
   \log\!\left(
       \frac{\mathcal E_H^{-1}\mathcal H_s(U;m)}
            {\langle\Psi_H,\mathcal H_s(U;m)\rangle}
         \right).}                                                  \tag{4}
$$
This is an ordinary finite exterior logarithm at
constant term one. Keep the scalar line separately.
At $m=0$ the denominator equals
$$
       \exp\{u_s-S_s(U;\beta_s)-I_s(U)+(R_s)_\emptyset(U)\}
$$
by [reset (1)](overlap_occupied_reset_dec24.md),
blob **24c9d1a2838b102f244d857bf10b0a29ab61f043**,
including the bare startup interpretation. It
cannot vanish on this chart. Here $R_s$ is the
regular exponent at $s$. The exceptional gas is
empty on the chart. The field-independent
factor need never be bounded below separately.

In fact (4) is **exactly** the sum of the
particle–hole graph of the retained displacement
$C_s$ and the projection of the positive-degree
part of $R_s$ onto the indicated exterior space.
The displacement is off diagonal from the
occupied to the empty space. Its exponential
replaces each occupied basis vector by its sum
with its image under $C_s$, as in integrand §1.
The projected excitation letters anticommute with
each other, so these even exponentials multiply
by addition of their exponents. Their constant
term is one. This proves the formula and its
uniqueness, irrespective of the representatives
of projected kernels. At flat links the retained
displacement is zero. Since the ket is even,
the two-excitation coefficient of (4) is the
two-excitation coefficient of the numerator
divided by the **full** line coefficient.

In particular neither (4) nor its two-slot reading
is the quadratic obtained by setting all
uncentered retained fields equal to zero in the
ordinary density logarithm. That quadratic has
the strictly positive fluctuation term of
[retained mass (1)](overlap_full_activities_mass_dec24.md),
blob **0aa6b687dda987bc925a66dca1d0703ac8201db0**.
Undoing the contact and performing the change
of basis before the projection is essential.
For example the pairing specifying the line in
(4) uses every word of $\Phi(\Psi_H;\eta)$
in (1). A truncation to two external legs before
this pairing is invalid. Conversely (4), the
line and $\mathcal E_H$ reconstruct the complete
ket. Equations (1)–(3) specify how it is used in
the physical source integral.
## 3. Locality and projection

Use the actual connected covers and slot moments of
[components §1](overlap_occupied_components_dec24.md),
blob **78e89b5f5123d3c7a9104642d7f2c4751a5217e4**.
There are two distinct operations here.

* The representatives in the regular exponent
  have the anchored bound of reset (1), including
  the six gauge derivatives in the stated directions
  and the full $h^{|I|}(1+d_o(I))^2$ on a slot
  list $I$. The exceptional coefficients have the
  hit bound, their true assignments, inconsistency
  tests and small factor of reset (1). They are
  kept in the packing, with value control on their
  branch. There is no such assertion as a smooth
  logarithm through all changes of flags.
* To pass to the intrinsic tensor in (4), project
  each leg by $1-H$ or the conjugate occupied
  projection. These kernels have two exponentially
  summable endpoint bounds, including the supports
  read, by [bands §§2–3](overlap_occupied_bands_dec24.md),
  [rotation §§2–4](overlap_occupied_rotation_dec24.md)
  and components §3. On the bare chart one can
  use the original gapped Wilson expansion. Use
  the same curved graph bounds for the displacement,
  which has just two slots.

For detail, if the original cover has size $n$
in balls of radius $b=b(x_s)$, adjoining a path
of lattice length $r$ to each leg costs at most
$C(1+r/b)$ more balls per leg, by a subdivision
into successive intervals of length $b$. Reduce
the output cover exponent to a fixed positive
$\alpha$ small enough that the path weights
are summable with two spare length moments.
Alternatively a kernel summand already on a
connected support of length $r$ is covered by
walking its spanning tree twice. The new
slot moment is bounded by the old one times
the product of $(1+r)^2$ for the attached
paths. Each of at most six differentiated
kernel factors costs at most a further
$C(1+d_o(I))^{12}$ in total for translating
the allowed directions, using the kernel
moments for displacements on its own paths.
Since $d_o(I)\le C b(1+n)$, this costs
$C(1+b)^{12}$ after paying from a spare
cover exponent. Distributing the derivatives
costs at most $C(1+|I|)^6$. The ordinary
endpoint sums cost at most $C_L^{|I|}$.
Thus for a smaller fixed letter weight,
chosen with $h$ sufficiently large, the
projected norm at the regular chart is bounded
by $C_L(1+b)^{12}\|E\|$ for the array $E$.
For values alone one can omit the polynomial
in $b$. Projection does not change the exterior
degree. At identity the displacement vanishes
and this last value estimate applies directly.
In particular the differentiated array bound
is still uniform since $(1+b)^{12}w(x_s)$
is bounded. All these losses are only for
reading the output, never iterated.

In the original representation, taking terms
of diameter at least $d$ costs at most
$C\exp(-c d/b)$ in lattice distances on
decreasing the cover exponent. The same
conclusion holds for the projected coefficients
by the preceding argument. In physical length
units this radius is $a_s b(x_s)$ and
$$
 a_s b(x_s)=
     \frac{\lceil(\log(x+s\ell))^2\rceil}{n_0 L^s}
                          \longrightarrow 0\quad(s\longrightarrow\infty).
$$
These estimates use constants independent of
depth and period. The prescribed gauge rows,
scalar and graph are kept with their own
coefficients and local expansions. No estimate
on a sum of unremoved vacuum constants over
the whole torus is inferred. At a fixed retained
scale the radius is that of the chosen effective
action. The microscopic spacing goes to zero.

## 4. The charge of the entire output

Conjugate creation by a quarter turn of particle
number and removal by its inverse, thus multiplying
them by $\mathrm i$ and $-\mathrm i$. The relative
charge of every unmarked coefficient is zero
modulo four. Indeed [words (5)](overlap_occupied_words_dec24.md)
and the untwisted index theorem apply also on
the saturated sectors. In the rectangular
substitution, preservation of the plus and
minus source slots preserves their difference.
The rank of the output reference differs from
the plus rank by a multiple of four by bands (6).
Thus (4) is invariant. Directly on the local
lists the same assertion holds by
[charge §1](overlap_charged_charge_dec25.md).
Changes of reference allow a change by four,
contractions remove opposite charges, and the
gauge, wave and scalar subtractions are neutral.
This proves invariance also with all terms that
came from higher fermion degrees and on each
assigned exceptional contribution. In particular
the two-particle and two-hole tensors of (4)
are identically zero, at every momentum and on
the whole chart. No assignment of continuous
axial symmetry was made.

Each occurrence of (2) has charge two modulo
four. For the local integration without the
external leg factors, the coefficient of degree
$k$ in $m$ has charge $2k$ modulo four.
The rule persists under division by the line
and the logarithm by multiplication of series
(the line is even in $m$). The same-type
quadratic is odd, the scalar and opposite-type
quadratic even. The source factors and contacts
in (3) must be restored before differentiating
a physical reading. These last parity statements
concern the localized perturbation and do not
assert parity of every uncentered observable.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
