# Checked fourth-order data for four-dimensional N=1 SU(2)

Independently derived and checked by Codex, based on remote
`94ee92aff3fed66efdfbf133fa4e779945c7138a`. This file records checked results;
it does not assert that the repository's fixed lattice action has a quartic
supersymmetry completion.

## 1. Full stationary quartic action, including all three field sectors

Use the repository's Euclidean Clifford convention and invariant adjoint
pairing. The continuum action is

$$
S=\frac12\sum_{\mu<\nu}\langle F_{\mu\nu},F_{\mu\nu}\rangle
 +\frac12\langle\psi^T C,\gamma\cdot\nabla\psi\rangle,
\qquad
\delta_\xi a_\mu=-\psi^TC\gamma_\mu\xi,
\qquad
\delta_\xi\psi=-\frac14[\gamma_\mu,\gamma_\nu]F_{\mu\nu}\xi.
$$

The repeated pair in the last expression is summed over all ordered
directions. Consequently its coefficient for a fixed pair with
$\mu<\nu$ is $-\gamma_\mu\gamma_\nu F_{\mu\nu}\xi$.

For a Gaussian stationary block, let $a_1,\psi_1$ be the linear stationary
lifts. Let $G_g,G_f$ be the inverses of the fine quadratic Hessians after
adding the block penalties, in the gauge treatment in which those inverses
exist. Their existence and locality are assumptions in this general formula.
The gauge source of the cubic action has a pure gauge part

$$
(J_g)_\mu
=-\partial_\nu[a_{1\nu},a_{1\mu}]
 -[a_{1\nu},\partial_\nu a_{1\mu}-\partial_\mu a_{1\nu}]
$$

and a gluino part. With $[T_a,T_b]=\epsilon_{abc}T_c$, the latter is

$$
(J_\psi)_\mu^c
=\frac12\epsilon_{acb}\psi_1^{aT}C\gamma_\mu\psi_1^b.
$$

The fermion source, with the constant invertible charge-conjugation matrix
removed from the equation, is

$$
N=\gamma_\mu[a_{1\mu},\psi_1].
$$

Stationarity to degree two gives

$$
a_2=-G_g(J_g+J_\psi),\qquad \psi_2=-G_f N.
$$

Substituting these into the action plus Gaussian penalty yields exactly

$$
\boxed{
S_{\mathrm{eff},4}
=\frac12\sum_{\mu<\nu}
 \langle[a_{1\mu},a_{1\nu}],[a_{1\mu},a_{1\nu}]\rangle
-\frac12\langle J_g+J_\psi,G_g(J_g+J_\psi)\rangle
-\frac12\langle N^TC,G_fN\rangle .
}
$$

Thus the pure gauge quartic consists of the displayed continuum contact
minus $J_gG_gJ_g/2$; the mixed quartic is
$-J_gG_gJ_\psi-N^TCG_fN/2$; and the four-gluino quartic is
$-J_\psi G_gJ_\psi/2$. The transpose identity
$G_f(-k)^TC=CG_f(k)$, together with the Grassmann signs, fixes the minus
sign of the fermion term. Direct substitution into the stationary action
checks all three signs and coefficients independently of the Ward test.

### Full four-gluino polarization

Take four independent odd generators $\theta_i$, fine spinor columns
$u_i$, colors $t_i$, and momenta $p_i$ with total momentum zero.
For the current coefficient write

$$
j_{ij,\mu}=[t_i,t_j]\,(u_i^TC\gamma_\mu u_j).
$$

Since $C\gamma_\mu$ is symmetric, the coefficient of
$\theta_i\theta_j$ in the cubic gauge source is $-j_{ij,\mu}$.
The full coefficient of $\theta_1\theta_2\theta_3\theta_4$ is

$$
\boxed{
-\langle j_{12},G_g(p_1+p_2)j_{34}\rangle
+\langle j_{13},G_g(p_1+p_3)j_{24}\rangle
-\langle j_{14},G_g(p_1+p_4)j_{23}\rangle .
}
$$

The two orders of each pair cancel the overall factor $1/2$. The middle
plus sign is the interchange needed to move
$\theta_1\theta_3\theta_2\theta_4$ into the fixed external order.

## 2. Exact off-shell Ward calculation

`independent_fourpoint.py` implements the full SU(2) color algebra, the four
Euclidean gamma matrices, the Majorana bilinear, and a Grassmann algebra.
Its four external momenta are

$$
(1,2,0,-1),\quad(-2,1,3,0),\quad(0,-1,2,1),\quad(1,-2,-5,0).
$$

The first three are independent. No external equation is imposed. The code
uses a modewise identity block with inverse widths $6$ for the gauge
field and $2$ for the gluino, so its exact resolvents are

$$
G_g(k)=[(k\cdot k+6)\mathbf1-kk^T]^{-1},\qquad
G_f(k)=[2\mathbf1+\mathrm i\gamma\cdot k]^{-1}.
$$

This choice makes every tested coefficient a Gaussian rational number;
it does not implement the continuum-to-lattice reconstruction.

It constructs the stationary fields through degree three and evaluates
$\delta_0S_4,\delta_1S_3,\delta_2S_2$ separately. Both field sectors
$A^3\chi$ and $A\chi^3$ pass for all four basis choices of the
supersymmetry parameter. For its first parameter component the three
$A^3\chi$ coefficients are

$$
-\frac{10846903}{3901500}-\frac{211965071}{11704500}\mathrm i,
\qquad
\frac{112282}{13005}+\frac{20999531}{780300}\mathrm i,
\qquad
-\frac{22837697}{3901500}-\frac{51513947}{5852250}\mathrm i.
$$

Their sum is exactly zero. The three $A\chi^3$ coefficients are

$$
-\frac{23773657}{10534050}+\frac{21430928}{2926125}\mathrm i,
\qquad
\frac{960661}{1755675}-\frac{7061776}{1755675}\mathrm i,
\qquad
\frac{18009691}{10534050}-\frac{28983904}{8778375}\mathrm i.
$$

Their sum is also exactly zero.

I separately read and ran the separately written primary implementation
`sym_quartic.py`. Its gauge inverse width is $2$, its
momenta and polarizations differ, and it computes the three quartic action
sectors directly. All original checks passed. `independent_components.py` then tests
all eight placements of the odd external fields and all four basis
supersymmetry parameters at another polarization seed: 32 additional exact
Ward identities passed. The source signs and the stationary quartic action
agree between the two implementations.

## 3. First nonlinear closure checked by differentiating the stationary map

`closure_replay.py` tests an interacting solution through degree two.
Its first wave is a gauge field with momentum $(1,\mathrm i,0,0)$,
polarization $(0,0,1,0)$, and color $T_1$. Its second wave is a
gluino with momentum $(1,-\mathrm i,0,0)$, polarization the fourth
spinor basis column, and color $T_2$. The quadratic fermion response is
obtained by inverting the Dirac equation at momentum $(2,0,0,0)$.
The complete gauge and fermion equations vanish through degree two.

For the primary implementation's modewise identity block, the stationary map returns
these interacting fields exactly through that degree. The code then
substitutes the coarse field plus a nilpotent even multiple of one blocked
supersymmetry variation, solves the stationary equations again, applies the
other variation, and extracts the derivative. It subtracts the reverse
order. This differentiates the stationary map rather than assuming that
the continuum closure passes through it.

For parameters along the first and fourth spinor basis columns, the result
agrees exactly with

$$
[\delta_\xi,\delta_\zeta]a_\mu
=2\zeta^TC\gamma_\nu\xi\,F_{\nu\mu},\qquad
[\delta_\xi,\delta_\zeta]\psi
=2\zeta^TC\gamma_\nu\xi\,\nabla_\nu\psi
$$

through degree two on that interacting solution. The quadratic gluino
coefficient is $2\mathrm i$ times the fourth spinor basis column in
color $T_3$, with the fixed external and parameter Grassmann order.
This is an explicit on-shell nonlinear closure check for the stated block,
not a proof of the repository's finite-spacing algebra.

## 4. A regulator-specific fourth-order coefficient for the existing action

Unlike the previous modewise tests, this result uses the actual Hessian
formula in `n1/gauge_block.md`. Work in its physical coordinates $a=JA$,
where

$$
J(-k)^{-T}H_g(k)J(k)^{-1}=(\mathbf1+zE(k))T(k),
\qquad T(k)=z\mathbf1-kk^T,\quad z=k\cdot k.
$$

The regular scalar covariance satisfies $R_s(0)=1/6$: its contact term
is $1/6$, and each nonzero reciprocal image has a zero cell factor.
The normal convergence stated in the repository permits this evaluation.
For a common scale $k\mapsto\tau k$, the degree-four coefficient of
$w(\tau k)^2-1$ is $-z^2/6$, while that of
$L_s(\tau k)^2$ is $z^2$. The reconstruction satisfies $J(0)=1$,
so the degree-two coefficient of
$J(-\tau k)^{-T}H_W(\tau k)J(\tau k)^{-1}$ is $T(k)$.
The nonzero-image terms have no contribution at total degree six.
Therefore the first correction to the continuum gauge Hessian is the exact
homogeneous coefficient

$$
\left.\frac1{6!}\frac{\mathrm d^6}{\mathrm d\tau^6}
\left[J(-\tau k)^{-T}H_g(\tau k)J(\tau k)^{-1}\right]
\right|_{\tau=0}
=\frac56\,z^2T(k).
$$

There are no corrections of degrees three, four, or five in these
coordinates. Equivalently the degree-two coefficient of $E(\tau k)$
is $5T(k)/6$.

For two on-shell external gluinos their exact gauge vertex is the
continuum current in these coordinates, after choosing coarse external
columns $\chi_i=\Pi(\tau p_i)u_i$. The current obeys
$(p_i+p_j)\cdot j_{ij}=0$. On conserved currents, the difference of
the gauge inverses is therefore the analytic matrix

$$
\left[J(-k)^{-T}H_g(k)J(k)^{-1}\right]^{-1}-T(k)^{-1}
=-(\mathbf1+zE)^{-1}E,
$$

where the inverse symbols in this equation act on the conserved-current
equation; gauge representatives have the same pairing. Consequently the
degree-two coefficient of that difference at common scale is
$-5T(k)/6$.

An exact four-leg example is

$$
\begin{aligned}
p_1&=(1,\mathrm i,0,0),&u_1&=(1,0,0,0)^T,&t_1&=T_1,\\
p_2&=(1,-\mathrm i,0,0),&u_2&=(0,0,0,1)^T,&t_2&=T_2,\\
p_3&=(-1,0,\mathrm i,0),&u_3&=(-\mathrm i,1,0,0)^T,&t_3&=T_1,\\
p_4&=(-1,0,-\mathrm i,0),&u_4&=(0,0,\mathrm i,1)^T,&t_4&=T_2.
\end{aligned}
$$

All four Dirac equations hold, all four momenta are null, and the first
three momenta are linearly independent. The complete channel data are

| Pairing | Pair momentum squared | Color and spin current contraction | Grassmann sign |
|---|---:|---:|---:|
| 12,34 | 4 | $-2\mathrm i$ | +1 |
| 13,24 | -2 | 0 | -1 |
| 14,23 | -2 | $-2\mathrm i$ | +1 |

Thus the degree-two coefficient of the existing lattice tree functional
minus the continuum tree functional, after eliminating the gauge field, is

$$
\frac56\left[4(-2\mathrm i)-(-2)(0)+(-2)(-2\mathrm i)\right]
=\boxed{-\frac{10}{3}\mathrm i}.
$$

This is the coefficient of the fixed product of four external Grassmann
generators. It is computed by `fixed_action_four_gluino.py`. To restore the
continuum four-gluino tree functional one must add

$$
\frac12\left\langle J_\psi,
\left(\left[J(-k)^{-T}H_g(k)J(k)^{-1}\right]^{-1}-T(k)^{-1}\right)J_\psi\right\rangle
=-\frac12\langle J_\psi,(\mathbf1+zE)^{-1}EJ_\psi\rangle,
$$

which has the opposite coefficient $+10\mathrm i/3$ in the example.
The current inverse difference is analytic near zero, so this matching germ
has no channel pole there. This local momentum germ is not a demonstrated
global periodic or gauge-covariant completion.

The separate note `NATIVE-FOUR-GLUINO-MATCHING.md` gives the actual native
gauge-covariant subtraction

$$
\Delta S_4=-\frac5{12}\sum_\mu
\langle j_{\chi,\mu},L_{s,U}j_{\chi,\mu}\rangle,
$$

where the site current is defined by
$\langle j_\chi,b\rangle=\chi^TC\gamma_\mu[b_\mu,\chi]/2$.
It proves cancellation at homogeneous degree two for every conserved
four-gluino current and independently expands its Grassmann signs to obtain
$+10\mathrm i/3$ in the example. It does not claim exact
Ginsparg–Wilson chirality preservation or a full quartic Ward identity.

This mismatch alone is not a supersymmetry no-go theorem: a supersymmetric
higher-derivative interaction can alter continuum tree amplitudes. It does
give a concrete quartic effect of the present gauge action, and shows that
agreement of all cubic on-shell vertices does not establish agreement of
four-point amplitudes.

## Scope still requiring proof

The fixed lattice action has not been shown to obey its quartic Ward
equation. Its cubic correction is supplied only by an existence argument,
so a representative or a full deformation complex is needed for that
calculation. The modewise stationary tests verify the full N=1 SU(2)
tensor mechanism, but do not provide a local gauge treatment for all
continuum modes, a globally gauge-equivariant lattice block, quantum
counterterms, or a continuum-limit construction.
