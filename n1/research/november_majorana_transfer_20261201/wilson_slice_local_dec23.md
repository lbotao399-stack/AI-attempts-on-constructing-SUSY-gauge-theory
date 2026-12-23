# Transfer spectrum of a local Wilson gluino in a plaquette frame

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270).
Wilson–Majorana C14, D01, D02, D04 and D10. Li Botao, operator.
OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Keep the [physical spin structure, mass cap and divisor](wilson_slice_target_dec23.md)
through **bf7d99cf1de367acb44cdcaa0200d83a1d9a66bc**.
Here any $N\ge36$ with $\beta\to\infty$ and
$4\le\beta\le B_0\log N$ suffices, for fixed $B_0$.

## 1. Remove the paths to the cube corners

At the spatial site $x$ take the two negative plaquettes of
[rows §1](wilson_slice_rows_dec23.md), now based at $x$ itself.
For example take the ordered directions $(-1,-2)$ and
$(-1,-3)$, where the numbers denote spatial axes.
Use the same ordered Gram–Schmidt frame with zero on its
exceptional set. There is **no path to another root**.
One of its vectors contracted against one spin component of
$\lambda(x)$ is an invariant odd field. The entire frame is
defined on the very same gauge links as the Wilson action.

More generally take a fixed finite list of spatial plaquettes,
translated with $x$ and transported to $x$ by fixed paths of
bounded length. For the link product
$U_f=q_{0,f}1-i\boldsymbol q_f\cdot\boldsymbol\sigma$ in Pauli
matrices use $x_f=\sqrt\beta\,\boldsymbol q_f$ in that frame,
as in [ordered slice (1)](../joint65_20261211/wilson_slice_limit_dec12.md),
blob **f3c7dcc0c2942c6a53b9fbcdb10d286c8c4a0ea5**. Let $h$ be
an adjoint covector function of this list, equivariant for
simultaneous adjoint rotations, of at most fixed polynomial
growth and continuous outside a null set of the limiting
Gaussian law specified below. Use the Euclidean adjoint metric
to read vectors as covectors. The rows include $F_{ij}/g$
for any spatial four-leaf clover, since it is the average of
its four oriented scaled faces. All these functions are fixed
as the cutoff changes.

In the [sheet convention §1](../joint65_20261211/wilson_sheet_limit_dec12.md),
blob **4a02a828eed4a2d5f9a73ab9516ac700cc98cc26**, take the
single coherent insertion $C_\lambda=cB$ or $Bc^\dagger$
with its original spin matrix and $B=vF$ the scalar spatial
weight times canonical Fock density. Use
$W_x=h B^{-1}C_\lambda$ with the color evaluation understood.
For a spatial counting profile $f$ of squared norm at most one put
$$
 R=B^{1/2}\left(\sum_{x\ {\rm sites}} f_x W_x\right)B^{-1/2}.
$$
Use the physical transfer $T'=B^{1/2}KB^{1/2}$ with kinetic
convolution $K$, on Gauss invariants. For positive eigenvalues
$\tau_i$, thermal weights $w_i=\tau_i^N/Z_1$ and ratio
$r=\tau_j/\tau_i$ the spectral mass of an entry is
$(w_i+w_j)|R_{ij}|^2$ at $r$. Write $\mu_R$ for this measure.
For the finite patch Gaussian expectation $\mathbb E_{\rm G}$
we prove, with a constant depending on the fixed geometry,
$$
 \boxed{\begin{aligned}
   \limsup_{\beta\to\infty}\ \sup_{m,f}
                   \mu_R((0,\infty))&\le C\mathbb E_{\rm G}|h|^2,\\
   \limsup_{\beta\to\infty}\ \sup_{m,f}
             \mu_R(|\log r|\le u)&\le C u^4\mathbb E_{\rm G}|h|^2
                                    \qquad(0<u\le1).
 \end{aligned}}                                                     \tag{1}
$$
The constant is independent of polynomial degree and of the
approximants below. Finite spin and profile sums follow by the
triangle inequality for the weighted matrix entries.

## 2. The Gaussian norm of the approximation error

For the unit spatial lattice let $C_s$ be the linear spatial
curl, $X=C_s^\dagger C_s$, $H=[X(X+4)]^{1/2}$. Use the centered
Gaussian of covariance $C_s H^{-1} C_s^\dagger$ restricted
to the specified faces with three independent colors.
The inverse is on the nonzero spectral space. This is the
commuting face part of ordered slice (1). The actual distribution
on the spatial slice is positive, with density given by the
diagonal of $(T')^N/Z_1$ traced over Fock space.
Its joint moments tend to the indicated Gaussian moments by
that theorem, uniformly in the mass. The second moment gives
tightness. Higher even moments give uniform integrability for
every fixed power. Each subsequential limit has the same
moments as the Gaussian, which is determined by its moments
in every real direction. Thus expectations of polynomially
bounded functions continuous almost everywhere for that
Gaussian converge too, by truncation. This includes squared
differences against a fixed polynomial.

For the two negative faces the covariance is nonsingular.
Indeed a nonzero linear combination of their boundary rows
is nonzero by the private bond in each. It lies in the
orthogonal complement of the kernel of $C_s$. Its quadratic
form under $H^{-1}$ is strictly positive. The six real
coordinates thus have a density. Parallel vectors and zero
vectors form a null set. Multiplying the two input vectors
by $\sqrt\beta>0$ leaves their ordered frame unchanged.
At each finite cutoff the exceptional set is Haar null
by the private links as in rows §1.

For any two such functions $h,h'$ with corresponding
operators $R,R'$ the [coherent calculation (1)](wilson_joint_odd_blocks_dec14.md),
blob **cc6dac600abbedcea6c5fbd9a239033720b0cbf2**, gives
at fixed links
$$
 \|R-R'\|_{\rm op}^2\le
 \frac{C}{1+m}\sum_{x\ {\rm sites}}|f_x|^2
                    |h((x_f)_x)-h'((x_f)_x)|^2 .                   \tag{2}
$$
Here $(x_f)_x$ denotes the translated patch, and the norm is
on its Fock fiber before restricting to invariants. Indeed in
the unitarily equivalent balanced frame a single annihilation
row has squared norm its anticommutator with its adjoint,
using the inverse spatial Wilson scalar matrix bounded above
by $(1+m)^{-1}1$. The creator uses the same bound. The
fiberwise unitary does not change it. Taking both orders of
the thermal square and using spatial translation invariance
bounds the mass of the difference by $C$ times the one-patch
spatial mean square error. This also proves the first line
of (1). The bound persists under restriction to any set of
state pairs.

Polynomials are dense in the Gaussian square norm on the
finite-dimensional support, by the Hermite expansion.
Extend such polynomials off the support and average under
simultaneous color rotations, pulling the output back by
the inverse rotation. Probability Haar averaging preserves
polynomials, gives equivariance and does not increase the
error to $h$. It therefore suffices to prove the second line
of (1) for an equivariant polynomial with a common bound.
No angular derivative is applied to the measurable frame.

## 3. All fixed polynomial moments of the transfer ratio

For a polynomial use [odd spectrum (1)–(6)](../joint65_20261211/wilson_odd_spectrum_dec12.md),
blob **1636635cdf20454b26a61d527e62a8ed91c01581**.
The nonlocal coefficients in $B^{-1}C_\lambda$ have the same
exponential path expansion used for a single magnetic plane
in sheet §1. The fixed extra face factors and paths preserve
odd parity, bounded support enlargement and that exponential
tail. Equivariance makes every full insertion gauge invariant.
For the $n$th transported mark of odd spectrum (2), at any
fixed $n$, its two-order squared norm is therefore the Fourier
sum of the spatial anticommutator with displacement tail
bounded by $C_{n,h}\exp(-c_{n,h}|z|)$ at displacement $z$.
This is odd spectrum (5)–(6), before taking a limit.

At fixed displacement truncate walks at fixed length, take
the ordered slice limit, then remove the truncation with
that bound. By [the polynomial rules (5)–(8)](../joint65_20261211/wilson_patch_limit_dec12.md),
blob **626607a1cbf3dc60934ca61aba658e8ec6a4ce16**, the leading
transport acts on the centered free mark by
$$
                 \mathcal T R^{(n+1)}=R^{(n)}\mathcal T,             \tag{3}
$$
where $\mathcal T$ is the centered Gaussian transfer times
the flat Fock density. In detail a face before a derivative
is $C_s A$ in real bond coordinates $A$, one hit is its
boundary row divided by two, and further hits disappear.
Unscaled transport paths become identity after all derivatives.
The kinetic conjugation is the terminating commutator series
with the Gaussian Laplacian, lowering the coordinate degree
at every commutator. Choose its order above that degree and
the order required in odd spectrum §3 at each fixed step.
Conjugation by the spatial weight supplies the other factor
of the transfer. The uncentered weighted adjoint becomes the
ordinary adjoint after centering. These operations give (3)
on polynomials times Gaussian vectors exactly as for a
single magnetic factor in sheet (5). Use $X+\varepsilon 1$
in that calculation with $\varepsilon>0$ and remove it at
fixed degree as in the polynomial rules. The only additional
terms from conjugation contain $\varepsilon A$, tending to
zero in every fixed Gaussian moment. This follows mode by
mode from variance $1/\sqrt{v(v+4)}$ for $v\ge\varepsilon$
and Wick pairing. No inverse transfer acts on a thermal state.

For clarity the oscillator eigenvalue at degree $q$ follows
directly. In a mode of eigenvalue $v>0$ of $X+\varepsilon 1$
write $h_v=\sqrt{v(v+4)}$ and use the coordinate $y=\sqrt{h_v}A$
of variance one in the square of the top vector. Conjugating
the scalar transfer by that vector and dividing by the top
eigenvalue gives a Gaussian conditional expectation. Completing
the square gives conditional mean $r_v y$ and variance
$1-r_v^2$ with $r_v=2/(2+v+h_v)$. Hence
$$
 \mathbb E\!\left[e^{t y'-t^2/2}\mid y\right]
            = e^{r_v t y-(r_v t)^2/2}.
$$
Taking coefficients gives eigenvalue $r_v^q$ on the Hermite
polynomial of degree $q$. Independent modes multiply. In the
flat fermion factor the one gluino creates one excitation
with energy $E_m(l)$ at momentum $l$ and bounded spin row
as in sheet §§2–3, for either vacuum order.

Use the Gaussian orthogonal decomposition by total Hermite
degree of the polynomial vector $h$. At degree zero its
expectation is invariant under all adjoint rotations and
therefore zero. At degree $q\ge1$ represent its component
by its symmetric tensor on the one-particle span of the
patch, with the Hermite isometry. Explicitly the Wick product
of $q$ linear coordinates maps to $\sqrt{q!}$ times the
symmetrized tensor of their one-particle rows. The inner
product identity follows by pairing all $q$ coordinates on
one side with those on the other, in the $q!$ orders.
With the original Fourier measure $d^3k/(2\pi)^3$ on the
principal cube, a face row is the corresponding shifted row
of $C_s(k)/\sqrt{h(k)}$, where
$$
 a(k)=\sum_{i\ {\rm spatial\ axes}}|e^{ik_i}-1|^2,\qquad
 h(k)=\sqrt{a(k)(a(k)+4)},\qquad
 2\cosh\omega(k)=2+a(k),\quad\omega(k)\ge0 .
$$
Here $a(k)$ is the curl symbol of sheet §2, unrelated to
lattice spacing. Include the three colors in the rows. The
squared integral of the degree-$q$ tensor, summing output
colors, is exactly the Gaussian squared norm of that
component.

For momentum $p$ of the spatial profile use the following
positive reference measure. Integrate that tensor in its
$q$ independent momenta $k_1,\ldots,k_q$ with the product
Fourier measure, contracting its output color with the
one-fermion vacuum row of sheet §2 **before** squaring the
norm. In the first order take
$l=p-\sum_{i\ {\rm bosons}} k_i$, in the adjoint order take
the conjugate polynomial and the adjoint spin row with
$l=-p-\sum_{i\ {\rm bosons}} k_i$. Take all momenta modulo
$2\pi$. Place the two respective squared norms at
$$
 r=\exp\!\left[\mp\left(E_m(l)+
                  \sum_{i\ {\rm bosons}}\omega(k_i)\right)\right] . \tag{4}
$$
The upper sign is the first order. Sum over positive degrees
and use the weights $|\widehat f(p)|^2$ of sheet §2. For
each fixed polynomial the support stays in a compact subset
of $(0,\infty)$ uniformly in $m$. Different degrees are
orthogonal, also after applying (3).

To verify the moment hypothesis of odd spectrum (3), first
use independent $l,k_1,\ldots,k_q$ in the fixed-displacement
calculation. The two orders carry phases
$\exp[\pm i(l+\sum_{i\ {\rm bosons}}k_i)\cdot z]$ respectively
and (3) multiplies their squares by $r^{2n}$. All factors
are bounded for fixed $n,h$. Indeed the transverse face
rows are bounded by $C\sqrt{a(k)/h(k)}$, also with positive
$\varepsilon$, and the spin row is bounded on the mass cap.
Gaussian contractions within the initial polynomial converge
with the same bounded covariance integrals. Omitting a ball
of radius $\delta$ about zero in each independent momentum
costs at most $C_{n,h}(\delta+1/N)^3$ in total. Off those
balls the Riemann sums and removal of $\varepsilon$ are
uniform in $m$. This proves the displacement formula even
for moving masses. Now change variables from $l$ to $p$ in
each order. For every $p$ the possibly exceptional $l=0$
is a null set of the boson momenta since $q\ge1$. Bounded
convergence thus gives a continuous density in $p$. Its
Fourier coefficients are exactly the displacement formula.
The uniform exponential tail at the start of this section
identifies its Fourier series at every $p$, with uniform
convergence of the thermal sums by truncating displacements
first. This is the required moment comparison, including
for arbitrary unit spatial profiles by translation invariance.
Odd spectrum (4) now applies to every continuous test of
$r/(1+r)$.

## 4. A common bound as the degree increases

On the finite-dimensional span of the patch face rows the
squared norm of restriction to $\omega(k)\le2u$ is at most
$C u^4$ times the full squared norm. Indeed choose a fixed
orthonormal basis of that span, omitting dependencies.
Every basis function has norm at most $C|k|^{1/2}$, and
$\omega(k)\ge c|k|$ on the principal cube. Cauchy–Schwarz
in the basis and radial integration give the bound.
For (4) with $|\log r|\le2u$ it suffices to impose this
restriction on the **first** tensor factor. The remaining
factors keep their full norm. The spin contraction at the
dependent momentum $l$ has uniformly bounded norm. Thus the
two orders together cost at most $C u^4$ times the squared
Gaussian norm at degree $q$, independently of $q$.
Sum by orthogonality. Take a continuous majorant between
the energy intervals $[-u,u]$ and $[-2u,2u]$ in the comparison
of §3. This proves the second line of (1) for polynomials.
Apply (2) and then take the Gaussian error to zero in the
square root of that line. This proves (1) for the actual
frame and the other stated functions.

In particular every fixed physical transfer energy band
has vanishing two-weight mass for these unit rows as the
spacing goes to zero. The order of limits in (1) supplies
no power of the spacing at a shrinking energy threshold.
A physically normalized supercurrent has additional inverse
powers of the spacing.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
