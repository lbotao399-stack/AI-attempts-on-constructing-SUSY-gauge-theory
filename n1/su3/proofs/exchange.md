# Noisy block inverse and a nonzero two-current exchange

OpenAI Codex, 2027-01-01. D01.2. Apply
[the noisy inverse §§1–3](../../research/overlap_adjoint_20261205/overlap_coincident_marks_inverse_dec26.md)
and [the marked exchange §§1–3](../../research/overlap_adjoint_20261205/overlap_original_current_exchange_dec27.md)
with [sixreadings](sixreadings.md) and [massdefect](massdefect.md).
Only the completed hierarchy is transformed. In particular
the two same-cell subtractions of sixreadings §3 are
combined before any estimate.

## 1. Admissible sources

At fixed period keep every coordinate of $\chi_{b_i}$
of block §2 on distinct nested positive physical widths
$u_i=ab_i$, increasing in $i$. Thus divide the noisy
entries of births by $u_i^{5/2}$, fixed numbers here.
Use left generators $\eta$ and allow bounded real
gauge tests $h_i$ in a tilt $e^{\sum g_i h_i}$ on
the fixed graph. Keep other ordinary, gauge, equation,
current and output entries as polarizations, of fixed
finite degree. The numerical coefficient at zero
odd and polarized sources is at least
$\exp(-\sum |g_i|\|h_i\|_\infty)$ by the actual
positive vacuum including its normalizing denominator.
Use the scalar closure for the inverse. Open outputs
can be tested as spectator coefficients with their
own nilpotent parameters and the same unit coefficient.

Let $W=\log Z$ of this polynomial and
$J_{ij}=\partial^L_{\eta_j}\partial^L_{\eta_i}W$
at zero other sources except the tilt, with zero
$\eta$. For the direct sum of all its coordinates
put $C_\oplus=\oplus C_i$. Then
\[
 \Re(J C_\oplus)\ \ge\ \tfrac13(1+1/\sqrt3)^{-2}1,\qquad
                      \|J^{-1}\|\le 4+2\sqrt3.                     \tag{1}
\]
Indeed put $r_i=b_i/b_{i-1}$ for $i>1$ and set
$S_{i,i-1}=r_i^{-1/2} Q_{r_i}$ on the intervening
links, zero elsewhere. By block §2, $\|S\|\le1/\sqrt3$
and $1-S$ on the observations gives the first noisy
coordinate and fresh noises. The exact matrix
$JC_\oplus$ is the positive tilted average of
\[
 (1-S)^{-1}\operatorname{diag}\left(
 c_{b_1}1+b_1^{-1}Q_{b_1}D_m^{-1}Q_{b_1}^t,
 c_{r_2}1,\ldots,c_{r_p}1\right)(1-S)^{-t},
 \qquad c_r=(1-r^{-1})/2 .
\]
Both factors use the same links and commute through
the spin pairing. Odd singles vanish. For
$\lambda'=m+(1-m)\lambda$ with $\Re\lambda=|\lambda|^2$
one has $(1+m)\Re\lambda'=|\lambda'|^2+m$.
Normality gives $\Re D_m^{-1}\ge(1+m)^{-1}$,
so the first real part is at least $1/2$ for
$0<m\le1$. Every later one is at least $1/3$.
Conjugating costs at most $\|1-S\|^2$ in the
lower bound. At $m=0$ use the same argument on
the invertible set. On its complement both
the empty and two-slot coefficients vanish by
finite §4 and the untwisted index of flux, since
each chirality has even nullity and total nullity
cannot be two. No higher minor is dropped.

## 2. Two additional physical directions

Use a row of $J^\sharp$ with fixed vector index
and a unit Weyl output test. Use the row at the
actual cutoff and the same physical factor there
and in the reflected channel. Its free $S$ row
has squared norm six, since each of the six
increasing Clifford products in short_rank §3
is unitary. Take two real smooth integral-one
bumps near $e_4,2e_4$ in short §1 units, rescaled
about the same plane at a fixed interior $q$.
Call the fields $J_i$. For sufficiently small
fixed bumps and sufficiently large fixed $q$,
the limiting field-order matrix satisfies
\[
 G_{ij}=\omega((\Theta J_i)J_j),\qquad
 G=G^*,\quad G_{11}>0,\quad G_{12}\ne0,\quad\det G>0.              \tag{2}
\]
Indeed the normalized conserved row is
$\sigma_q S+\tau_q T$ in short_rank §3, so
the sharp projection is $(\sigma_q-\tau_q/2)S$,
whose modulus factor tends to one. The map
back from the free readings on these rows
is scalar up to $O(\epsilon_q^2)$ with inverse
cost $P_q^C$ there. Remove the common nonzero
scale in both entries. By wick (6) and short_rank
(2) the matrix approaches the free smeared one,
whose small-radius limit is
\[
   {288\over\pi^4}
      \begin{pmatrix}2^{-7}&3^{-7}\\3^{-7}&4^{-7}\end{pmatrix}.
\]
The determinant after removing the scalar is
$8^{-7}-9^{-7}>0$. Positivity of the limiting
reflected form gives Hermiticity. The four supports
have positive mutual distances, so all pair
subtractions between them vanish. Use massproducts
(4) with (2) on the large fixed periods and
then the large cutoffs there. This gives strict
lower margins on the absolute entries and
determinant without assuming finite reflection
positivity.

Add probe sources $\zeta$ on $\Theta J_1,J_1$
to the transformed variables. Use marks $\tau$
on $\Theta J_2,J_2$. At zero tilt a single noisy
coordinate paired with a probe or mark vanishes
by the absence of an invariant octet vector at
that corner. The limiting probe Jacobian and
the rows of derivatives of the mark means
with respect to the probes are
\[
 J_P=\begin{pmatrix}0&-G_{11}\\G_{11}&0\end{pmatrix},
 \qquad (0,-G_{21}),\qquad (G_{12},0).
\]
The signs come from moving a left polarization
through one odd field. Equal-charge entries in
the last two rows tend to zero by massangle §3.
They need not vanish at finite $m$. Hence the
combined inverse is uniformly bounded on the
tails, also for a sufficiently small tilt box
at fixed period. Indeed by masswindows (1)
on each coefficient, the bounds on the compact
tilt boxes are uniform including fixed derivatives,
by testing with the tilt times products of $h_i$.
Use (1) at zero and a smaller box by continuity.
For the noisy inverse alone use (1) directly
throughout the compact real box.

## 3. Differentiation at fixed classical coordinates

Put $s=(\eta,\zeta)$, $v=(\varphi,\psi)=\partial_s^L W$.
Solve for $s$ in the spectator and classical
algebra by degree. Subtract known coefficients
and apply the body inverse at every positive
degree, starting with the inhomogeneous linear
terms in the marks. This gives the unique inverse.
All operations through fixed degree are continuous
under the stated scalar and matrix margins. Thus
the fixed coefficients and tilt derivatives pass
to the limits on these domains. No noiseless raw
row has been inverted.

Form $\mathcal K=W-s^t v$ at that inverse and
$\Gamma=\mathcal K-W|_{s=0}$. In the latter term
keep the marks. Stationarity cancels the chain
terms on the first derivative. On the second
one the derivative of the inverse contributes
the negative inverse Jacobian times the mixed
derivative of the mean, by differentiating the
defining equation at fixed $v$. With the two
left derivatives first in $\tau_1$, then in
$\tau_2$, at $v=0$ and zero spectator and tilt
values, the limiting exchange and full answers are
\[
  X=(0,-G_{21})J_P^{-1}(G_{12},0)^t
     =|G_{12}|^2/G_{11}>0,\qquad
  \mathcal K_{12}=-G_{22}+X=-\det G/G_{11}<0,\qquad
  \Gamma_{12}=X .
\]
In the product for $X$ the right row is transposed
with its opposite ordering of the odd derivatives,
which cancels the inverse-derivative minus sign.

For the partial transform at $\zeta=0$ let $\psi_*$
be the probe mean on the partial inverse. Then
$\partial_\psi^L\mathcal K(\varphi,\psi_*;\tau)=0$
and
$\mathcal K(\varphi,\psi_*;\tau)=
\mathcal K_\eta(\varphi,0;\tau)$ coefficientwise
by uniqueness. Differentiating the section,
including $\psi_*$, restores $-G_{22}$ at zero.
The noisy mixed block there is zero by colour.
Add small real multiples of opposite corresponding
rows in a fifth ball common to the two marks and
disjoint from the four original supports. Their
profiles can overlap. The two strict real-part
signs persist by continuity, using the completed
current pair of currentpair §§1–3 on that ball.
The stationary restriction continues to hold.
This supplies an overlapping test in the same
prescription without bounds on an unsubtracted
microscopic exchange.
