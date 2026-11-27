# Full kinetic normalization and the complete clover current

Human operator: Li Botao. Actual AI system: ChatGPT, GPT-6 Astra Pro.
27 November 2026, America/Los_Angeles. Issue149, task `cliff40-15`, PR166.
Input: `2ff35ee69e7c133c65a9efdfd465145e667ff2aa`.

**The reviewed Wilson score remains exactly 1008/25=40.32. Requested 40.33
is not established.** The new calculations sharpen the original physical
normalization problem and prove additional full-field bounds. They do not
change the source family, regulator, mass tuning condition or milestone map.

## 1. Exact positive coefficients and the original signed denominator

The [complete coefficient theorem](normalization/complete_kinetic_coefficient_normalization.md)
proves that every mixed coefficient is nonnegative:

\[
[z^jt^k]\,
\frac{\operatorname{Pf}\!\left(
C\left[D_W(m)+\frac{1+z}{2}
\bigl(|K+m|-(K+m)\bigr)+tF^\dagger F\right]\right)}
{\operatorname{Pf}C}\ge0.
\]

Here `K` is the full original Hermitian kinetic matrix, `z` marks the
auxiliary correction, and `t` is the original full-source probe.
The theorem includes noncommuting source Grams, every source coefficient
and all kernels. At zero source the original partition is the integrated
even coefficient sum minus the odd sum; the comparison integral is their
sum. Its cost is therefore exactly

\[
\frac{\text{even sum}+\text{odd sum}}
     {\text{even sum}-\text{odd sum}},
\qquad
\text{cost}\le4\ \Longleftrightarrow\
5\,\text{odd sum}\le3\,\text{even sum}.
\]

These are kinetic polynomial degrees, not physical fermion parity sectors.
All positive source contributions still use the original vacuum denominator.
The needed uniform coefficient balance on the actual tuned domain remains
unproved. A complete compatible twelve-coordinate auxiliary example has
correction trace `8|m|` and comparison cost at least `1/m^2`, with a strictly
positive original Pfaffian. Thus small correction trace and degree do not
bound this majorant's normalization.

## 2. Exact thermal heat supremum and a degree-four tube

The [thermal-holonomy theorem](spectral/thermal_holonomy_heat_bound.md)
retains the original antiperiodic sign and all three adjoint colors. It
determines the exact gauge supremum of the full heat trace: four times the
cube of the scalar periodic heat trace, multiplied by twice that periodic
trace plus the antiperiodic trace. Equality is attained on the full flat
field with a half-turn temporal holonomy.

For the ninth eigenvalue of the entire `12N^4` Hermitian kinetic matrix,
ordered increasingly with all multiplicities,

\[
\lambda_9(K)>
\frac{\log(36/35)}{1024N^2}>
\frac1{36864N^2}.
\]

The lowest eight eigenvalues remain and may vanish. Consequently,

\[
-\frac1{36864N^2}\le m<0
\quad\Longrightarrow\quad
\deg_z\le4,
\qquad
\sup_U\operatorname{Tr}\bigl(|K+m|-(K+m)\bigr)=16|m|.
\]

The interpolation degree four and trace budget are attained by a complete
original flat thermal field. This is a degree/trace domain; it is not a new
bounded-normalization domain. Its negative endpoint extends beyond the
earlier `-1/(12N^4)` endpoint only for admitted periods starting at 57.

The [general count theorem](spectral/full_kinetic_degree_and_mass_roots.md)
also bounds both the interpolation degree and the number of original
fixed-background vacuum Pfaffian zeros in `[m,0]`, with multiplicities, by

\[
6e^2\left(1+N\sqrt{\frac{\pi|m|}{16}}\right)^4.
\]

It does not count roots of the integrated physical Ward numerator.
On the degree-four tube the original vacuum zero count is at most four.

## 3. The physical clover current really can saturate a kernel

The [complete physical construction](physical_ward/clover_current_kernel_obstruction.md)
specifies every original compact link at every `N>=3`, including all admitted
B08 periods. It gives an exact four-dimensional thermal Wilson kernel,
while all four outputs of one original clover current saturate it:

\[
w_0(U)=0,\qquad P_{0,I}(U)\ne0,
\qquad
\lim_{m\to0}m^2\frac{|P_{m,I}(U)|}{|w_m(U)|}
=\frac{4096}{625N^8},\qquad |I|=4.
\]

Thus raw-adjoint gauge cancellation cannot be extended by claiming that
the gauge-singlet current annihilates every kinetic kernel. The proof also
classifies all bare-zero kernels as dimensions 0, 4 or 8. Dimension eight forces
every original clover to vanish.

The [complete current pole theorem](physical_ward/complete_current_mass_pole_bound.md)
then proves, for every fixed compact field and every finite complete pure
clover-current source family,

\[
m^{\min(k,2)}\frac{P_{m,I}(U)}{w_m(U)}
\text{ extends analytically through }m=0,
\qquad |I|=2k.
\]

The second-order bound is sharp. Its constants and neighborhoods are
field dependent; it does not justify exchanging the mass limit with the
original gauge integral.

## Verification and acceptance

Four exact finite programs passed **123 declared grouped checks**:
`24+41+33+25`. The 4096 source subsets, 972 physical rows and 976 augmented rows
are fixture sizes, not extra check counts. The mass-pole corollary adds no
new check count. Independent review controls are recorded separately.
The programs certify their finite statements; the analytic arguments
supply the arbitrary-gauge and arbitrary-period results.

Each component has a separately attributed internal AI analytic review
and replay. Shared suggestions and proof contributions are disclosed.
No external human refereeing or Lean/formal verification is claimed.

See [the acceptance review](scope/continuation_scope_review.md),
[verification manifest](verification_manifest.json), and
[work packet](WORK_PACKET.md). Original B08 remains open: the actual
tuned-domain normalization and conditioning, required physical Ward
residual and compatible interacting trajectory are still missing.
All original criteria, weights, route records and assessment remain.
