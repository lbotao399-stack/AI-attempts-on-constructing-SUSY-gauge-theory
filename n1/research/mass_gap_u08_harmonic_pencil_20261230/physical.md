# Critical heights on the original smooth harmonic fibres

**Conditional corollary for U08/U09.** On the controlled class below,
at fixed physical period and fixed observing data, the four-dimensional
critical volume is $O(\rho^2(\alpha+\rho)^2)$. For the positive paired
four-slot reading the corresponding contribution divided by the
**unmarked** partition function is at most

$$
 C L_w^8\,\beta^{-2+\epsilon}\,\rho^2(\alpha+\rho)^4. \tag{1}
$$

Here $\epsilon>0$ is the slack in the retained row bound. Constants
may depend on the fixed box, critical multiplier, period, plateau and
data class. There is no uniform assertion in the period from this argument.

## 1. Inputs and conventions

All relative source links on this page refer to the input
[47db564ac7205541c90d4ffd1342910fe930c3be](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/47db564ac7205541c90d4ffd1342910fe930c3be).

* Use the positive orientation and half overlap of
  [Measure §§1–4](../overlap_adjoint_20261205/measure_and_chiral.md)
  with the four spin seams of
  [AP §§1–3](../overlap_adjoint_20261205/overlap_antiperiodic_hierarchy_dec25.md).
  The gauge links are periodic. Use one adjoint $SU(2)$ Majorana field,
  $D_m=D+m(1-D)$ and the **same** $m=a\rho>0$ throughout, as in
  [Start §2 (1)](../mass_gap_d01_vanishing_sea_mass_20261229/start.md)
  and [Physical §1 (1)](../overlap_adjoint_20261205/PositiveHistory/physical.md).
* Take the actual charged
  [AP toron, items 1–2](../post100_actual_physical_source99_20261230/U08-U09-actual-original-AP-flat-toron-first-order-fine-gauge-response-and-conditional-harmonic-scale-dec30.md)
  and vary all four bare Cartan harmonics in physical coordinates
  $\theta$ about it. Use a fixed inner box and a larger complete box
  with positive margin. In a common frame keep the same residual links
  under Cartan multiplication. For the geometry take the global
  $O(a\zeta)$ deviation and the separated rank-eight cluster of
  [packet 100, first construction paragraph](../post100_actual_physical_source100_20261230/U08-U09-actual-controlled-near-flat-noncommuting-harmonic-nonlinear-determinant-sublevel-dec30.md),
  uniformly on the enlarged chart. Work on a fixed ball containing the
  boxes and inside this chart, shrinking the boxes once as needed.
* For the **weighted** statement use the smaller class of
  [packet 101, paragraphs 2–6](../post100_actual_physical_source101_20261230/U08-U09-actual-fixed-small-smooth-harmonic-fiber-log-score-local-low-Pf-floor-source-weighted-exclusion-dec30.md).
  Write $U_\mu(x)=\exp(a\theta_\mu T)\exp(a A_\mu(x))$ with fixed
  Cartan generator and the toron included in the angular origin.
  The physical Fourier moment
  $\sum_k(1+|k|/a)^P|\widehat A_\mu(k)|\le\zeta$ is fixed sufficiently
  small, with the volume-normalised transform, shortest momenta and
  the large fixed $P$ of that input. At fixed residual $y$ take its
  logarithmic density estimate $\|\nabla_\theta\log w\|\le L_w$,
  $1\le L_w\le C(1+\beta)$, for $w=g\,p_{\rm high}>0$ on the complete
  enlarged box. Here $g$ includes the original gauge weight and
  $p_{\rm high}$ is the original high Pfaffian factor. $L_w$ is distinct
  from the scale ratio of Start.
* Use the positive conditional reading $P_{fg}$, the original retained
  $T$ rows and the two-pair bound from
  [packet 100 §4](../post100_actual_physical_source100_20261230/U08-U09-actual-smooth-near-flat-harmonic-high-overlap-determinant-ratio-and-two-pair-source-cancellation-dec30.md).
  Specifically $d_1^2 P_{fg}\le C\|f\|^2\|g_{\rm row}\|^2
  \le C a^2\beta^{-2+\epsilon}$ for the two massive heights
  $d_1\le d_2$ below. This is a pointwise hypothesis on the admitted
  rows, uniform in the genuine conditional auxiliary draws. We write
  $g_{\rm row}$ to distinguish the row from the gauge weight.

These are imported inputs. The following argument replaces the
fourth-derivative determinant slice and retains a small factor from
the second massive height.

## 2. Why the three-derivative hypothesis applies

Here are details of the scale dependence in the low-block transfer.
Use the free symbol and the uniform Wilson-kernel gap in the construction
above. Stars on subscripts denote the matching flat field. Up to three
physical angular derivatives the Wilson kernel difference is
$O(a\zeta)$, since each term has one bounded hop and each derivative
of the link exponential supplies a factor $a$. The same holds for
$D-D_*$ by the resolvent formula for the sign on fixed contours around
the two separated bands. Positive-order derivatives of either $D$ are
$O(a)$. All these estimates are in operator norm, independently of the
number of lattice sites.

Use the fixed low spectral circle of radius $c_0 a$ with distance
$\gtrsim a$ to the normal spectra. For $j=0,1,2,3$ each angular
derivative of order $j$ of the resolvent is $O_j(a^{-1})$ by the
product rule, since each added resolvent pairs with a derivative of
$D$. The resolvent identity gives $O_j(\zeta/a)$ for the difference.
The contour length is $O(a)$. Thus the projections $P,P_*$ and the
compressed operators satisfy

$$
 \|P-P_*\|_{C^3}=O(\zeta),\qquad
 \|DP-D_*P_*\|_{C^3}=O(a\zeta),\qquad
 \|D_*P_*\|_{C^3}=O(a).
$$

In the second estimate insert the extra spectral parameter in the
contour integral. This avoids an apparent $1/a$ loss on differentiating
the identifying unitary. $P_*$ is constant on the flat chart, since
it includes all spins of the two fixed charged momenta. Both projections
respect chirality and quaternionic reality by conjugation symmetry of
the spectral cluster. The unitary

$$
 W=(PP_*+(1-P)(1-P_*))(1-(P-P_*)^2)^{-1/2}
$$

takes $P_*$ to $P$ and satisfies $\|W-I\|_{C^3}=O(\zeta)$ by the
convergent binomial series. This formula preserves both symmetries.

Form $D(1-D)^{-1}$ **on the low space only**. Its transported version
is obtained by applying $X\mapsto X(1-X)^{-1}$ to $W^*DPW$ and
restricting to $P_*$. The above bounds put $X$ in a fixed ball about
zero of radius less than one. After division by $a$, the two Weyl
blocks differ from their flat counterparts by $O(\zeta)$ in $C^3$.
The half-overlap identity $D+D^*=2D^*D$ gives skew-adjointness of
the low Cayley operator by multiplying on the left by $1-D^*$ and
on the right by $1-D$. Grading-Hermiticity then makes it off-diagonal.

In the quaternionic frame of
[the affine note, first paragraph](../post100_actual_physical_source100_20261230/U08-U09-actual-quaternionic-two-by-two-affine-harmonic-pencil-uniform-quadratic-sublevel-dec30.md),
the free linear Weyl term is $q I_2$. Here $q$ is a fixed nonsingular
real-linear coordinate on the four displacements. The free symbol is
smooth at zero with this first derivative, so after evaluating it at
$a$ times the physical displacement and dividing by $a$, its nonlinear
remainder is $O(a)$ through three derivatives on a fixed box. Consequently
the transported normalised block is $q I_2+E(q)$ with

$$
 \|E\|_{C^3}\le C_0(\zeta+a)=:\alpha .
$$

A fixed change of ball radius rescales input and output by the same
constant and is absorbed in $C_0$. Take $\zeta$ small first and $a$
small afterwards. The hypotheses of [part 2](proof.md) follow with
constants independent of the mass and the residual in this class.

## 3. Two uses of the volume theorem

Write $s_1\le s_2$ for the two quaternionic singular values. For the
massless and massive heights one has

$$
 c_i^2=\frac{(a s_i)^2}{1+(a s_i)^2},\qquad
 d_i^2=c_i^2+(a\rho)^2(1-c_i^2),\qquad p_{\rm low}=d_1^2d_2^2 .
$$

The first identity follows by inverting the Cayley transform on the
skew-adjoint low block. The second follows by expanding $D_m^*D_m$.
The third uses the paired quartets of the balanced rank-eight cluster,
including zeros by continuity. For late cutoffs $a s_i\le1$, so

$$
 (a s_i)^2/2\le c_i^2\le d_i^2\le a^2(s_i^2+\rho^2).
$$

**Critical volume.** For a fixed $K>0$ let $S$ be the event that
some massless height is at most $K m$ in the inner box. The high gap
$\gtrsim a$ excludes high modes for small $\rho$. Then $s_1\le2K\rho$.
The singular-value estimate gives

$$
 |S|\le C\rho^2(\alpha+\rho)^2,\qquad
 s_2\le |q|+\alpha\le 2\alpha+2K\rho\quad\text{on } S . \tag{2}
$$

**Vacuum floor.** The product estimate gives
$|\{s_1s_2\le t\}|\le Ct^2$ in physical coordinates, including their
fixed Jacobian. For each $\theta_0$ of the inner box use the cube of
side $2r$ about it with $r=c/L_w$, where $c$ is fixed by the margin
and small enough that $w\ge e^{-1}w(\theta_0)$ there. Choose $t=c_1r^2$
with $Cc_1^2\le1/2$. Removing the entire product sublevel costs at
most $r^4/2$. The retained volume in the cube is at least $r^4/2$,
and $p_{\rm low}\ge a^4 t^2/4$ there. Thus for the unmarked integral
over the enlarged box,

$$
 Z_y=\int w\,p_{\rm low}\,d\theta
 \ \ge c_2 w(\theta_0)a^4 r^8. \tag{3}
$$

No inverse of a massless height occurs in this argument.

## 4. Transfer on the original measure

Keep the second factor in the low Pfaffian when using the paired
source estimate. On $S$, (2) gives the pointwise bound

$$
 p_{\rm low}P_{fg}
 \le C a^2\beta^{-2+\epsilon}d_2^2
 \le C a^4\beta^{-2+\epsilon}(\alpha+\rho)^2 .
$$

Average over the original conditional auxiliary probabilities. Multiply
by $w$, use (3) at the same $\theta$, then integrate on $S$ using (2).
This gives

$$
 \int_S w p_{\rm low}\,\mathbb E[P_{fg}\mid\theta,y]\,d\theta
 \le C L_w^8\beta^{-2+\epsilon}\rho^2(\alpha+\rho)^4 Z_y .
$$

This is the substitution into [`fiber_bound`](Source.lean) with
$A\asymp a^4$, $B=C a^4\beta^{-2+\epsilon}(\alpha+\rho)^2$,
$V=C\rho^2(\alpha+\rho)^2$. Use the physical angular Lebesgue
measure restricted to the enlarged box. Keep the common constant
Haar Jacobian in the residual measure. Integrating over any measurable
family of such complete fibres with bounded overlap gives
$\int Z_y\,d\nu(y)\le C Z_m$, where $Z_m$ is the original total
unmarked partition function. This proves (1).

On the fixed plateau of Start §2, $\rho=L^{-\lceil\sqrt{\lceil
N^\theta\rceil}\rceil}$ with $L>1$ and $0<\theta<1$, while the
running inverse coupling grows at most polynomially in $N$. Thus
(1) tends to zero there. The result does not bound the complement of
this smooth chart, establish all source or contact estimates, or
justify exchanging the cutoff and period limits. The counterexample
in [the finite matrix class](sharpness.md) gives no obstruction to a
stronger estimate for actual gauge responses.
