# Conditional covariance on the remaining product of balls

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C15 and C17. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [masks §3](overlap_hard_correlations_masks_dec24.md) and
[kernels (1)–(2)](overlap_hard_correlations_kernels_dec24.md)
through **87de3251d0d6df68e36bb3e972164731bd51b81c**.
Set $\delta=\beta^{-\kappa/2}$. Work in the original
tree gauge with the frame integrations kept separately.

## 1. Fixed shells for a pair of histories

Condition on the actual coarse links. Draw two hard
histories independently. Take the union of marked cells
of masks §3, and freeze *both* fields in its closed
20-cell neighborhood. Let $I_1,\ldots,I_n$ be the
components of this frozen set, joining distances at most
four. Inside each component retain the **unordered pair
of entire restrictions**. Thus one binary choice per
component assigns the two histories there. Order the
components and the two alternatives measurably by any
fixed coordinate ordering. Identical alternatives can
use a fair redundant sign. Outside the frozen set,
integrate each remaining hard variable on $|X_e|\le\delta$.

Here are the support facts for this disintegration.

* Whether a marked cell belongs to the union is determined
  on the frozen set by the unordered restrictions and
  the common coarse data. The product of balls forces
  every remaining cell to be unmarked. Swapping a whole
  component cannot change the union.
* A plaquette meeting no remaining link uses frozen hard
  variables in at most one component, since its starting
  cells are at distances at most two from each other.
  Such faces stay admitted under all swaps.
* At a face meeting a remaining link, each incident
  hard logarithm has size at most $\delta$, and the
  reference plaquette $R_p$ is one or a coarse face
  with chord at most $\delta$. Indeed a crossing step
  in the reference uses exactly the prescribed coarse
  link, and only crossing both directions produces a
  coarse face. The relevant bases are within two cells
  of the remaining link. Even with all remaining balls
  doubled this face has chord at most $9\delta$.
  Hence these faces are in a fixed compact subcollar
  for all sufficiently large $\beta$.

The argument works when either set is empty. Conditional
densities on the remaining balls for each of the two
assignments are the original ones. To see this, partition
by the finite union of marks first, split the two Haar
products at the resulting deterministic frozen set,
then pair the frozen variables by swaps. Their reference
product is invariant under every swap. The indicator
of this union on each such fiber is exactly the product
of the remaining ball restrictions once the frozen tests
are passed. Sphere boundaries have Haar mass zero.

## 2. A positive hard curl with arbitrary coarse transport

For a variation $Y$ of all hard logarithms, with fixed
entries set to zero, let $B_CY$ be the list of
$\dot U_p R_p^{-1}$ at $U_e(t)=\exp(tY_e)R_e$ and $t=0$.
Here $B_C$ is the signed real curl, distinct from the
source matrix. Lie norms use the unit sphere metric.
Use the following positive matrix on **all** hard entries,
including the frozen ones, with the fixed identity on
each real Lie space in the diagonal term:
$$
 \begin{aligned}
 K&= B_C^* B_C+
    \operatorname{diag}_{e}\left(
       \sum_{\substack{p\ {\rm coarse\ faces}\\
                        d(p,e)\le 12}}\|1-C_p\|^2\right),\\
                 c_0\,1&\le K\le C_0\,1 .                            \tag{1}
 \end{aligned}
$$
Here $C$ as subscript refers to the coarse array.
This matrix is a comparison in estimates. No diagonal
term is added to the measure.

For the lower bound use the actual interchange words
of [whole coarse Haar §2](../joint65_20261211/whole_coarse_haar_covariance_20261212.md).
They express $U_eR_e^{-1}$ as an ordered product of at
most 18 conjugates of faces or inverse faces. Every side
path is within four coarse steps of $e$, since the two
paths are formed by reordering internal runs in a cell
and the one crossing in the given direction. At $t=0$
the derivative on a face costs $|(B_CY)_p|$, also for
an inverse. On the conjugator and its inverse together
it costs at most $2\|1-R_p\|$ times the norm of the
differentiated conjugator, by subtracting the conjugated
identity. The latter derivative costs at most the sum
of $|Y_f|$ over a bounded list of neighboring links
with multiplicity. Thus
$$
 |Y_e|\le C\sum_{\substack{p\ {\rm fine\ faces}\\d(p,e)\le4}}
   \left(|(B_CY)_p|+\|1-R_p\|
           \sum_{\substack{f\ {\rm hard\ links}\\d(f,e)\le4}}|Y_f|\right).
$$
Square and sum. All incidences are bounded, and each
nonidentity $R_p$ here is a coarse face within twelve
steps of the charged hard link $f$. This proves (1).
The upper bound and bounded range follow by finite
incidence. In particular this argument needs no chart
for a global coarse connection.

Let $V_\sigma$ denote the negative logarithm of the
single hard density at the component choices $\sigma$,
with respect to ordinary real coordinates on the
remaining balls. Up to constants it is
$$
 V_\sigma=\beta\sum_{p\ {\rm fine\ faces}} E_p
       -\sum_{p\ {\rm fine\ faces}}\log w(U_p)-\mathcal L
       -2\sum_{e\ {\rm remaining\ links}}\log(\sin |X_e|/|X_e|).
$$
On the doubled balls, with the subscript $g$ denoting
restriction to the remaining coordinates,
$$
 \boxed{\begin{aligned}
 \|\nabla^2 V_\sigma-\beta K_{gg}\|&\le C(\beta\delta+1),\\
 \nabla^2 V_\sigma&\ge c_1\beta\,1,\qquad
 \|(\nabla^2 V_\sigma)_{ef}\|\le C\beta e^{-c_2 d(e,f)} .
 \end{aligned}}                                                       \tag{2}
$$
Indeed $E_p=\|1-U_p\|^2/2$ in real quaternion coordinates.
The second derivative has the product of first derivatives
and a term with $1-U_p$. On faces touching the remaining
variables the latter costs $C\delta$ and the product
differs from the curl product by $C\delta$, by bounded
derivatives of the four factors near $X=0$ at fixed
$R_e$. The diagonal term of (1) is $O(\delta^2)$ here.
All these errors have bounded incidence. The Haar and
face log contributions to the Hessian are bounded on
this domain. For $\mathcal L$ use kernels (1) and the
two row sums. This proves (2), also for every convex
combination of the potentials, with no dependence on
the number of frozen sites. Large constants in the
potential on wholly frozen faces do not enter (2).

## 3. Spatial covariance, including the hard boundaries

Write $E_V$ for the normalized integral with $e^{-V}$
on these balls, where $V$ is any combination as in (2).
For functions with single-link Lipschitz constants
$F_e,G_f$ on the product, covariance is bilinear.
Then
$$
 \boxed{\displaystyle
 |\operatorname{Cov}_V(F,G)|
   \le \frac{C}{\beta}
   \sum_{\substack{e,f\\\mathrm{remaining\ links}}}
             F_e e^{-\alpha d(e,f)}G_f }                            \tag{3}
$$
for fixed $\alpha>0$. The constants are uniform in
all the conditional data of §1.

We give the boundary argument explicitly. Map each
real three-vector smoothly and radially into the doubled
ball, by a radius equal to $r$ through $5\delta/4$,
with derivative between zero and one and constant
before $2\delta$. Write $\pi$ for the product map.
The first derivatives have norm at most one, the second
at most $C/\delta$. On the full Euclidean space take
$$
               V_j=V(\pi X)+j\sum_{e\ {\rm remaining\ links}}
                                      (|X_e|-\delta)_+^4 .
$$
Its Hessian contains $D\pi^*(\nabla^2 V)D\pi$.
The extra chain derivatives are diagonal in links
and vanish for radius at most $5\delta/4$. Beyond this
radius the penalty has radial and tangential Hessians
at least $c j\delta^2$. At fixed cutoff and frozen data
the first derivatives of $V$ on the doubled product
are bounded. Therefore for all sufficiently large $j$
we have $\nabla^2 V_j\ge c_1\beta\,1/2$, with the
off-diagonal bound of (2) unchanged. The threshold for
$j$ need not be uniform.

For the diffusion $dX_t=-\nabla V_j(X_t)\,dt+\sqrt2\,dW_t$
with standard Euclidean Brownian motion, write $J_t$
for its derivative in initial data. It obeys
$\dot J_t=-\nabla^2 V_j(X_t)J_t$, $J_0=1$. Localize first
on bounded sets. Strong convexity gives a quadratic
Lyapunov bound by applying the generator to $|X|^2$,
hence no explosion, and contraction of solutions driven
by the same noise. These facts also justify differentiation
of bounded smooth Lipschitz tests by domination. For
$M_e=e^{\alpha d(e,f)}$ at fixed link $f$, conjugation
by the diagonal $M$ changes the Hessian in norm by at most
$$
        C\beta\sup_e\sum_{l\ne e\ {\rm links}}
         (e^{\alpha d(e,l)}-1)e^{-c_2 d(e,l)}
                          \le C'\alpha\beta
$$
by the two Schur sums for $\alpha<c_2/2$. The unbounded
penalty commutes with $M$. Choose $\alpha$ small.
The differential inequality for the squared norm
gives $\|M J_t M^{-1}\|\le e^{-c_1\beta t/4}$.
In particular the $(e,f)$ block of $J_t$ costs at most
$e^{-\alpha d(e,f)-c_1\beta t/4}$.

The normalized density $e^{-V_j}$ is invariant by
integration by parts. For the expectation semigroup $P_t$
and the corresponding stationary expectation $E_j$,
$$
 \operatorname{Cov}_j(F,G)=\int_0^\infty
                  E_j[(\nabla P_t F)\cdot\nabla G]\,dt .
$$
Indeed differentiate $E_j[(P_t F)G]$ using the generator,
then use synchronous contraction with a stationary initial
point for its limit. One can first use spatial cutoffs in
integration by parts since the density has quartic tails
and all gradients of the semigroup used here are bounded.
Apply the derivative estimate and integrate in time.
For the original tests first extend by nearest radial
projection to the closed balls, preserving each Lipschitz
constant, then smooth by convolution and take its width
to zero. Finally let $j$ tend to infinity. The bounded
continued potential and the integrable penalty at $j=1$
give dominated convergence to exactly the restricted
integral. This proves (3) without a boundary term or
a gap assumption on the full hard fiber.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
