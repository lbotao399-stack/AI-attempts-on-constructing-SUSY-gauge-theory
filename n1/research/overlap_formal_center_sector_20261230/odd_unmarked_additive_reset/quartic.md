# A four-slot term survives the common reset

This is a lower bound on the **connected coefficient of a
conditional ket**, prior to final pairing. We test the stronger
proposal to keep only a scalar and a displaced wedge through
order $1/y$. Use the first step $s=J-1\ge s_*$, real physical A
coefficients, the three colors and all four AP seams. Fix $L,h_*$
and the constants of [the step](README.md) before taking $y$ large.
The bounds are uniform for sufficiently large admitted side
$n=n_s$. Assertions about the integrated **step** use the stated
component and local comparison hypotheses.

## 1. Which coefficient to test

At an all-good coarse field $U$ no output flag is assigned.
With $H=P_L(U)$ expand in the excitation basis of the
filled range $\Psi_H$, using particles in $\ker H$ and
holes in $\overline{\operatorname{ran}H}$. For the excitation
polynomial $X$ multiply in that exterior algebra. Projecting
the generators maps formal coefficients to it. A bilinear
matrix is mapped by $D\mapsto (1-H)D H$. Denote the algebra
map by $\Pi_H$ in all degrees.

The connected four-slot coefficient is
$$
    \mathcal Q(U)=X_4/X_0-\tfrac12(X_2/X_0)^2
                       =\Pi_H[R_s(U)]_4 .                           \tag{10}
$$
Here $X_j$ are degrees of the **output in this basis**.
The reference displacement is itself an exponential of a
bilinear, and the packing is one. The scalar in this basis
is a nonzero exponential by the convergent regular expansion.
There are no odd degrees. This identity cancels the scalar
and every pure bilinear logarithm, including the stationary
displacement. It needs neither small volume times a site norm
nor the physical plus component, which vanishes on the odd
unmarked branch. There is no physical mass normalization in (10).

For unit site spin-color columns $f,l$ let $f'=\mathfrak j f$,
$l'=\mathfrak j l$, $\mathfrak j=-J_{\rm spin}$ times complex
conjugation. Test the projected tensor in the full canonical
exterior space with the unit coordinate wedge in order
$p_f p_{f'} h_{l'} h_l$ using the conjugate space for holes.
Projected coordinates themselves need not be normalized.
Write $\Omega(D)=\sum D_{ij}p_i h_j$. For $D$ commuting with
$\mathfrak j$, the coefficient of $\Omega(D)^2/2$ is
$$
   D_{f,l}D_{f',l'}-D_{f,l'}D_{f',l}
       = |D_{f,l}|^2+|D_{f,l'}|^2.                                  \tag{11}
$$
Indeed the four interleavings have signs $+,-,-,+$
for the two direct and two exchanged products with both
orders. The lower pair of entries in the matrix is
$(-\overline{D_{f,l'}},\overline{D_{f,l}})$.
Reversing the hole order reverses the result. There is
no conjugation in the cumulant. Quaternionic reality
supplies the conjugates on the real slice.

## 2. A nonzero gradient of the actual blocked graph

For this numerical jet only use the ordinary A torus of side
$n$ at the identity, retaining the true four-AP momenta.
Let $H_0=P_L(1)$, hold the coarse input fixed and vary just
the fine slice. Write $D[a]$ for the linear response of the
output graph $Y_0$ at the bare step. This is the fine
derivative of the matrix part of $W_1$ of [Grades](grades.md).
The bend $C_s$ depends only on the coarse argument,
$G_J=0$ and both repairs and the auxiliary clip act as the
identity in this germ. The graph is zero at the base and
$(1-H_0)D[a] H_0=D[a]$. It commutes with $\mathfrak j$ for
real $a$. The independent slice trees set their internal
edges to one. The auxiliary trees are immaterial to the
smooth column where clipping is inactive.

Choose an axis $\mu$. Vary every fine positive $\mu$-edge
crossing from one cell to the next by $\exp(v i\sigma_3)$
and leave every other link fixed. This is an allowed tangent
$a_\times$ for **every** tree. It is gauge equivalent, with
gauges equal to one at cell roots, to $\exp(v i\sigma_3/L)$
on all fine positive $\mu$-links. For $g_x U_{xy}g_y^{-1}$
use the site gauge $\exp(i\sigma_3 v r_\mu/L)$ at fine
cell offset $r$ on that uniform configuration. This produces
the crossing field even across a wrap. The coarse links stay
fixed.

In a charged color eigenline of that uniform connection,
the fine Fourier arguments shift by $\pm2v e_\mu/L$.
Every path of the actual four-box column supplies its
endpoint phase. The alias row is the corresponding row
with $p$ shifted by $\pm 2v e_\mu$ as well. The adjoint
action of $i\sigma_3$ has speed two on the real $1,2$
plane. Equations (1),(5) of A/ends and A/determinant (2),(5)
now show that the transferred occupied **subspace** is
the range of $P_L(p\pm 2v e_\mu)$. Indeed choose this shifted
projection as the temporary output reference, when the
alias graph is exactly zero. The exterior substitution
itself is independent of that choice. Return to fixed $H_0$.
For a moving projection $H(v)$ the graph over $H_0$ is
$(1-H_0)H(v)H_0[H_0H(v)H_0]^{-1}_{\rm ran}$ on that range.
Hence
$$
      D[a_\times](p)|_\pm
        = \pm 2(1-H_0(p))\,\partial_\mu P_L(p)\,H_0(p) .            \tag{12}
$$
Permuting the two charged lines changes only the sign choice.

Choose a unit plus spin $u$ and minus spin $\gamma_\mu u$.
Use real color $1$ at the output particle and $2$ at the hole.
Taking the off-diagonal real-basis color entry in (12)
keeps the factor two in modulus. At zero the continuous
symbol has $P_L(0)=P_-$ and
$\partial_\mu P_L(0)=i\Gamma\gamma_\mu/2$ by A/bands (4).
The chosen matrix element thus has modulus one there.
At **physical** momentum $p=(\pi/n)(1,1,1,1)$ it has
modulus at least $1/2$ for all large $n$ by the common
strip bounds. The zero argument is only a continuous limit.

## 3. A local covariance with a quantitative lower bound

Fix the particle site $o$ and $f$ as above. Write $l_z$
for the chosen hole spin and color at $z$. For the active
real fine coordinates $e$, set $d_{ze}=D[e]_{f,l_z}$, extended
by zero on tree indices. At fixed $L$ let $K_L,c_L>0$ bound
$$
 \sum_{z,e} e^{c_L(d(o,z)+d(o,e))}|d_{ze}|\le K_L .
$$
Use periodic maximum distance and the parent for a fine
argument. This follows by one marked argument in the actual
path sums of [Log](log.md). For the bare identity one can
also differentiate the inverse and projection once directly.
There is no dependence on a choice of tree for a crossing
derivative. Inserting the crossing tangent of §2 and the
unit-modulus AP plane wave at the hole in this **row** gives
modulus at least $1/2$. The tangent is one in the indicated
Lie component on crossings and zero elsewhere.

Take $R$ integral so $K_L e^{-c_LR}\le1/4$, $n>4R+8$.
Let $A=(2R+1)^4$, $B=L^3 A$ bound the hole sites and
positive $\mu$ crossings with parents in that ball.
Restrict both indices to this ball in the preceding test.
The modulus is at least $1/4$. Some fixed hole $l=l_z$
therefore satisfies
$$
     \sum_{e\ {\rm local\ crossings}} |d_{ze}|^2
                      \ge \frac1{16 A^2 B}.                         \tag{13}
$$
Indeed one crossing sum has modulus at least $1/(4A)$
and Cauchy–Schwarz costs at most $B$. The same hole works
for all trees because that restricted sum uses only crossing
derivatives on the same unrestricted graph.

Let $C_\vartheta$ be the ideal flat **slice** covariance
of N (14.6) at geometric tags $\vartheta$ without the
inverse coupling. On the active space $C_\vartheta\ge
\Lambda_L^{-1}1$ by the uniform upper bound $\Lambda_L$
on the Gram, from the two absolute sums of the affine rows.
Let $\xi$ have this real covariance. For the leading tensor
$$
   Q^A=\tfrac12\mathbb E_{\vartheta,\xi}\,
                   \Omega(D[\xi])^2 ,
$$
(11)–(13) imply
$$
       Q^A_{f,f',l',l}\ge \kappa_L,\qquad
       \kappa_L=(16\Lambda_L A^2 B)^{-1}>0 .                        \tag{14}
$$
The expectation uses a **single** Gaussian list. Inactive
entries are omitted. All other covariances including those
with internal links are kept. The full Gram upper bound
prevents correlated internal links from canceling (14).

## 4. Return to actual links

Use (8)–(9) of Grades at the physical fitted wave. At
startup the regular input is scalar with hit
$O(P g^3)$ after fixed cover and anchor changes, and the
exceptional input can occur only incident to a compulsory
product. Here $P=C_{L,h_*}(1+b+S_y)^C$, allowed to increase
finitely. The only four slots at the retained orders come
from the connected square of the linear graph. By [Reset](reset.md) (16)
the fitted wave changes the four-slot logarithm by at
most $P g|\zeta_s|\le P' g^3$, since $h_*^2|\zeta_s|
\le C_{L,h_*}g^2$ and the extracted linear stencil is
bilinear. Only the subsequent stencil redistribution
and scalar shifts are exactly bilinear or scalar in
the **logarithm**. On the all-good chart the signed
indicator differences vanish. Thus before projection the
four-tensor equals the lifted degree-four part of the
retained $\beta^{-1}$ term, within $P g^3$ at a site,
where $\beta=\beta_J^A$. Its completed numerical tensor, before cutting lifted
endpoints on the common hulls, is
$\beta^{-1} Q^A$.

Here are details on projecting it. In a ball of radius
$C_L b$ around $o$ including the comparison paths, express
the actual all-good field in one lifted axial gauge. Each link
differs from one by at most $C_L(1+b)^2t'$ by exchanging
steps and using **corrected** chords. Compare the response
coefficient at $f,f',l',l$ in that frame, choosing the
same AP trivialization on both germs. Take the canonical
axes in this frame as the actual tests. For any root
in the comparison the recentering and inverse slot
transports over its own short hull differ from the identity
by at most $C_L(1+b)^C t'$ in that gauge. A residual constant
root rotation is harmless by simultaneous color covariance.
The coefficient estimate in Grades includes all root sums
with an endpoint fixed and exponential span weights for $Q^A$.

Use the four single-lattice projection kernels, one per
leg. For each, paths of length $>c_L b$ cost
$C_L e^{-c'_L b}$ at fixed $L$. Shorter labels coincide with
the corresponding flat kernels within $C_L(1+b)^C t'$ in
both sums, by interpolating the lifted logarithms on the
ordinary comparison patch and using the unscaled first
derivative bound. Retain every crossed link and the AP
sign. Include every root within a further $C_L b$ in
this argument. For the leading connected tensor the
other roots cost an exponential tail by the same span
bound. For an error controlled only in the anchored
cover norm one may sum over the roots at the expense
of $C_L(1+b)^C$ by the spare cover exponent. Fix a
projected endpoint, sum its kernel, then count possible
anchors of the resulting original endpoint within
$C b(1+k)$ at cover $k$. All other projection entries
are individually bounded. This pays no volume power.
The lifted comparison thus costs at most $P g^3$
including the factor $\beta^{-1}$. At the numerical
flat arguments $\Pi_{H_0} Q^A=Q^A$ exactly by §2.

Combining these estimates gives
$$
 \left|\mathcal Q(U)_{f,f',l',l}-\beta^{-1}Q^A_{f,f',l',l}\right|
          \le P g^3,\qquad
 \Re\mathcal Q(U)_{f,f',l',l}\ge \kappa_L/(2\beta)                  \tag{15}
$$
after increasing delay since $\beta\le2y$ and $Pg\to0$.
This tests real parameters. For fixed $L$ the error is
$o(1/y)$ uniformly on the stated all-good charts.

For each odd class an actual nonempty test set is provided by
F/anchors §2 at side $n$, with the shifted cuts and the
signed unit lifts there. Use $n^{-4}$ balls on the coarse
links as in Odd/normalization §1. The corrected chords
are at most $\pi/n^2+4n^{-4}<t'/2$ for the admitted
large sides starting at the odd stop. In fact
$n_{s_*}^2\tau_{s_*}\ge16(1-o(1))$ and $n_s^2\tau_s$
increases thereafter. The argument applies on the
original branch, almost everywhere if using a density
defined only up to null sets. The balls do not carry a
claimed lower mass. The result precludes a displaced
wedge approximation with **connected** four-slot error
$o(1/y)$ on these charts. It is compatible with the
required scale $w_s$ since $g^2/w_s\to0$. It says nothing
about a signed cancellation after final pairing or
integration over the held field.
