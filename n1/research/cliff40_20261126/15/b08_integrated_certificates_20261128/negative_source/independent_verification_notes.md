# Exact verification of the complete source and winding theorem

Human operator: Li Botao. Exact-check author: ChatGPT, GPT-6 Astra Pro,
`/root/integrated_tuning`. The analytic proof is authored by `/root`,
with the mass-response contribution by `/root/acceptance_audit`.
The exact-check author identified the stronger directional winding
cutoffs during the independent test design. Their analytic acceptance
therefore belongs to a distinct reviewer, not this verification note.

Final successful command:

```sh
python3 -B verify_complete_source_spin_comparison.py
```

The current primary Python runtime supplies SymPy and python-flint
0.9.0. The first attempted invocation with `python3 -I -B` failed before
running any check because isolated mode suppresses the user site in
which python-flint is installed. No successful result is attributed to
that failed invocation. The command above ran to exit status zero.

The final program passes **six declared exact scientific groups and
247 internal assertions**. The certificate separately identifies its
actual Wilson fixture and its auxiliary finite-matrix fixtures.

## 1. Sharp directional winding count

The original Wilson factors satisfy, for each direction,

\[
(1+\gamma_\mu)(1-\gamma_\mu)=0.
\]

Consequently the complete `D_W^dagger D_W` stencil has displacement
in `{-1,0,1}` in every coordinate; its two-hop terms use two distinct
directions. This is true before any seam identification. The checker
multiplies every full spin/color block of the original rational Wilson
matrix and checks its entire resulting stencil.

A degree-`k` polynomial can therefore wind only when `k>=N`.
The original mass insertion `D_W` adds at most one directional hop.
The two same-direction hops in `D_W^dagger X_(e,a)D_W` also cancel by
the displayed Clifford product, so the same one-direction increment
applies to the link response. The derivative tails start at `N-1`.

The earlier total-hop count gave valid but weaker `N/2` bounds.
The stronger exponents are not obtained by deleting any path; the
same-direction two-hop coefficients are identically zero in the
complete original matrix product.

## 2. Full period-three thermal Wilson trace

The fixture has all `3^4=81` sites, all four spinor outputs and all
three adjoint colors: its matrix dimension is exactly `972`. Its
four constant link matrices are rational and do not all commute.
The complete original matrix is represented by the translation algebra
with full twelve-by-twelve spin/color coefficient matrices. All
eighty-one site translations and their actual seam phases remain.
This is an exact representation of the whole matrix and its trace.

The links do not satisfy the theorem's low-curvature bound. The fixture
tests only the complete path identities and exact derivatives, which
do not require that bound. The analytic gap supplies convergence in
the stated theorem domain. No sampled singular value is used.

For `m=-1/2592` and raw-source weight `1/7`, the difference between
periodic and temporally antiperiodic complete traces first becomes
nonzero at the following powers:

| Complete raw trace | First power | Periodic minus antiperiodic |
|---|---:|---:|
| `Tr[(D_W^dagger D_W+t^2 I)^k]` | 3 | `-41457398369046949/209952000000` |
| `Tr[(D_W^dagger D_W+t^2 I)^k D_W]` | 2 | `-827112429151/32400000` |
| `Tr[(D_W^dagger D_W+t^2 I)^k D_W^dagger X_(e,1)D_W]` for one original temporal link | 2 | `-156279032000497/236196000000` |

Every lower-degree trace agrees exactly. At the first possible degree,
replacing the power by the Chebyshev polynomial of the affine-normalized
argument multiplies the difference by its nonzero leading coefficient;
all lower terms still cancel. Thus the strict degree inequalities are
essential. These raw polynomial trace differences are not values of
the complete logarithmic norm or its full inverse-resummed derivative.

The original link response is checked both at an ordinary link and at
a temporal-seam link. It includes both the forward and the backward
hopping derivative, with their original signs.

## 3. Link rank, derivatives and every raw source coefficient

For every original direction, all three Lie algebra generators and both
seam signs, the checker constructs the complete derivative on its two
endpoint sites. That twenty-four-coordinate block is embedded in the
full original matrix. Its squared absolute matrix is Hermitian and
idempotent with trace eight, proving exactly rank eight and norm one.
It is not a restriction of the complete inverse in the source theorem.

A separate, explicitly auxiliary nonnormal complex matrix checks both
exact Jacobi trace identities for the mass and link first derivatives.
Another complete auxiliary six-generator Majorana Gaussian enumerates
all sixty-four source subsets, including all thirty-two odd subsets.
Its entire weighted coefficient norm satisfies the determinant identity
as an exact polynomial in the source weight.

The scalar checks establish the finite Chebyshev generating remainder,
the logarithm-series derivative and constant, the uniform ratio
`34559/34561`, coefficients `207366`, `1791642240`, `1194428160`, and
the complete `3N^4` source exponent with the exact `e^3` budget.

## 4. Scope

These checks verify finite algebra, normalization and the sharp winding
cutoffs. They do not evaluate the complete physical `N=36` gauge
integral, supply a physical numerator sign, control the original signed
partition ratio, or construct tuned masses. No score credit is inferred.
The companion distinct analytic review is needed for the full
regulator-uniform estimates.
