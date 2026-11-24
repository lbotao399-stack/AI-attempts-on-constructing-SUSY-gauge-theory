# Exact complete-source factorization for compact rough regions

**24 November 2026. Human operator: Li Botao. AI author: GPT-6 Astra Pro,
extraction agent. First Wilson block, all physical original coordinate
sources and all retained coordinates.**

This note makes the source reference in a rough-region expansion explicit.
It supplies a complete analytic coefficient bound for the bad interiors,
in addition to the already controlled boundary insertions. No reference
source polynomial is moved through a gauge integral on which it depends.

## 1. Conditional complete densities and the exact identity

Fix all actual gauge links and the independent forest orbit variables.
Use the universal original coordinate sources: their exact forest-frame
map `F` depends on those orbit variables, and is independent of the
nonforest fluctuations and of every auxiliary cut parameter. This is
the source list containing every original fine Majorana coordinate.
Its finite complete analytic row/column/rooted norm at the chosen positive
source radii is the `N_eta` used in the previous boundary estimates.

Write `rho_full(U)` for the exact fine-integrated Gaussian density on
all retained and original source coordinates, including its positive
scalar fine Pfaffian and its full normalization. For a whole-cell split
into `G,D_1,...,D_m`, write `rho_cut(U)` for the same expression with all
crossing hoppings deleted and every field and source coordinate retained.
The regions `D_i` have no direct hoppings between them. This auxiliary
fine matrix is block diagonal, so its complete density factors exactly:

\[
 \rho_{\rm cut}(U)=\rho_G(U_G)\prod_{i=1}^m\rho_{D_i}(U_{D_i}).
                                                               \tag{1}
\]

Each factor in (1) includes all retained cells and all original fine
sources belonging to that region. These are even Grassmann factors, so
their product has the same canonical orientation as the full identity.
The block normalizations multiply to the original `3^(-6 V_c)`.

Let `U_*` be the actual stationary configuration, held fixed in this
identity. Every displayed scalar coefficient is positive on the full
fine mass interval `|m|<=1/2592`. The ratios below consequently mean
the unique finite Grassmann inverse of that nonzero scalar coefficient.
There is no inverse of a physical retained Pfaffian. Direct cancellation
of the **full** densities gives

\[
\boxed{\begin{aligned}
 \rho_{\rm full}(U)={}&\rho_{\rm full}(U_*)\,
 \frac{\rho_{\rm full}(U)}{\rho_{\rm cut}(U)}\,
 \frac{\rho_{\rm cut}(U_*)}{\rho_{\rm full}(U_*)}\\
 &\times\frac{\rho_G(U_G)}{\rho_G(U_{*,G})}
      \prod_{i=1}^m
        \frac{\rho_{D_i}(U_{D_i})}{\rho_{D_i}(U_{*,D_i})}.
\end{aligned}}                                                 \tag{2}
\]

Every scalar and source factor in (2) is exact. In particular the first
factor still depends on the independent forest orbit variables through
the original source map. It remains inside their Haar integral. One may
factor its source-free scalar and its orbit-independent retained Gaussian
only if the remaining full source polynomial is explicitly left inside.

## 2. Complete analytic control of each bad interior

Within one complete bad region, compare its actual fine matrix with
the same regional matrix at `U_*`. Interpolate their matrices linearly.
Both endpoints and every interpolation retain the same internal forest
edges, full cell averages and Wilson diagonals. Their Hermitian parts
are convex combinations of the original positive edge energies, so the
same fine gap and the common complex inverse bounds hold.

The difference of the two complete hopping matrices has its entire
support inside the region. At the old positive analytic radius and
support weight its scalar-entry row/column/rooted budget is at most
9216, twice the boundary-hopping budget. Each difference has two unitary
endpoint terms instead of one. No Taylor expansion in the size of the
real rough field is made.

The exact relative logarithm has the same three complete source terms
and scalar trace integral as the boundary theorem. Its rooted norm is
therefore at most `2B`, where `B` is the explicit complete constant in
equation (4) of
[`anchored_boundary_density.md`](anchored_boundary_density.md).
Every atom meets the fine sites of `D_i`; there are `81 |D_i|` such
sites. The proof of that note gives a total weighted logarithm norm
at most `162 B |D_i|`.

Let `r_D_i` be the positive scalar ratio of the actual regional fine
Pfaffian to its value at `U_*`. Removing its scalar constant separately
from each labelled logarithm atom and exponentiating leaves the full
coefficient bound

\[
 \left\|\frac{\rho_{D_i}(U_{D_i})}
                    {\rho_{D_i}(U_{*,D_i})}\right\|
 \le r_{D_i}\exp[162B|D_i|]                                  \tag{3}
\]

when the norm sums every labelled support with its original weight.
If a connected support is required, adjoin its one-cell fine collar.
This adds at most `6561 a |D_i|` to the exponent, giving

\[
 \boxed{
 \left\|\frac{\rho_{D_i}(U_{D_i})}
                    {\rho_{D_i}(U_{*,D_i})}\right\|_{\rm anchored,a}
 \le r_{D_i}\exp[(162B+6561a)|D_i|].}                        \tag{4}
\]

A connected coarse component has a connected fine one-cell collar,
also when two successive coarse cells meet diagonally. If the designated
region is disconnected, retain the complete separate labels rather than
claiming its union is connected. The scalar regional comparison remains

\[
 25920^{-486|D_i|}\le r_{D_i}\le25920^{486|D_i|}.             \tag{5}
\]

The scalar ratio in (3)–(5) is kept in the scalar compact integral.
Thus every original source contact and every induced retained degree
is controlled by a finite cost per actual bad cell, without an
exterior-volume source factor.

## 3. The combined boundary and interior cost

For a connected rough component `D`, let `J` be its complete one-cell
collar. Combine its actual boundary relative logarithm, the negative
boundary logarithm at `U_*`, and its full interior logarithm in (2).
The first two costs are at most `B |J_fine|` each. The last costs at
most `2B |D_fine|`. Attach the collar once to the support of the total
exponential, not once to every monomial. Using

\[
 |J_{\rm fine}|\le6561|D|,
 \qquad |D_{\rm fine}|=81|D|,

\]

the whole complete marked relative factor has anchored norm at most

\[
 \boxed{
 (\text{its actual positive scalar factor})
       \exp[(6561a+13284B)|D|],
 \qquad13284=2\cdot6561+2\cdot81.}                           \tag{6}
\]

For several components, equation (2) is unchanged. Their boundary
interactions are those of
[`multicut_marked_chains.md`](multicut_marked_chains.md); the exact
full boundary factor is not replaced by a product of its one-component
values. Formula (6) supplies the connected-component size budget,
while the multicut chains retain the couplings between components.

The common positive scalar factor in (6) is precisely the type already
included by the actual compact scalar interface comparisons. The source
extension therefore has a fixed exponential cost per bad cell. It does
not turn a positive scalar pair estimate into an all-order marked
connected expansion without that expansion's further argument.

## 4. The GOOD factor and remaining exact integration

The factor `rho_G(U_G)/rho_G(U_*,G)` in (2) still contains every
GOOD fluctuation and every source term. Its nonconstant fine response
is small on the common analytic GOOD chart by the complete inverse
coefficient estimates and the size `g R=g^(7/8)`. Its original-source
central polynomial is treated with its declared positive mark radii.
Neither term is replaced by the scalar conditional measure.

The full scalar gauge integration also retains the exact action,
normalizers, Haar densities and rough-region domains. Equations (2)–(6)
identify its complete marked insertion and prove its deterministic size.
The uniformly pinned GOOD marginal ratio theorem supplies the matching
coefficient-valued comparison. The remaining all-order normalized block
factorization must still retain the GOOD factor just described and its
source-dependent reference.

For further gauge-dependent source substitutions beyond the universal
original coordinate list, their own full source-map variation must be
included in (2) and in the norm. Holding such a varying map fixed would
not be the original source identity. The universal list used here already
contains all physical original coordinate coefficients and all their
contacts and saturation terms.
