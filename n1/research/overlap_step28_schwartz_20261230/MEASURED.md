# A common vacuum sequence from measured current rows

[Guide](README.md) · [Ward identity in a time slice](FLAT.md) · [Flux sign](SIGN.md) · [Exponential moment](DISK.md) · [Selection](SELECTION.md)

[`VacuumSign.Sources.resolved` and `zero`](ChargeLimit/SelectedFlux.lean)
replace the scalar sign hypothesis in `Selection.Trial.zero`.
The inputs are the same analytic [trial boxes](ChargeLimit/ScalarSelection.lean)
and [volume matching](ChargeLimit/MatchedVolumes.lean), plus the
following current information, indexed by the very same period,
offset and displacement.

## What must be supplied

Fix a table [`Measurements`](ChargeLimit/MeasuredSign.lean) with
a real normalization $\alpha$, real band readings $b(a,b)$ and
reflected current readings $v(R,k)$ with errors $\epsilon(R,k)$
at every box. Think of the band as $g\cdot df$ for the even
time cutoff of [FluxSwitch](ChargeLimit/FluxSwitch.lean) times the
[fixed spatial cutoff](ChargeLimit/CurrentShape.lean). At the
reflected pair use the same cutoff divided by its $L^2$ norm for
the spatial shape $\phi$. Both tests are constructed explicitly.

[`Sources`](ChargeLimit/SourceRows.lean) quantifies over increasing
periods, arbitrary offsets and **varying** accepted displacements,
on sequences of bounded deficit and converging energy $E_i$.
One further subsequence must give all of the following.

1. There is a real component $g_4(t,z)$, jointly continuous at
   positive time, with $g_4(-t,z)=-g_4(t,-z)$. It satisfies the
   size bound of [the flux test](SIGN.md) at positive times. At
   spatial distance at least one-half require $C^n$ dependence on
   time, with a uniform bound on the last derivative for $|t|\le n$,
   for **one** $n\ge5$. All constants may depend on this extraction.
2. There is a continuous side term $P$. For each $0<a<b$ the band
   readings tend to the response in [FluxHalf](ChargeLimit/FluxHalf.lean)
   for $f(t)=\int\zeta g_4(t)$ and $P$. At each fixed band require
   $b_i(a,b)+2\alpha_i E_i\to0$. Require $\alpha_i\ge c>0$
   eventually on the extraction.
3. For each $R\ge1$ and **one signed real profile at a time**,
   $k\in C^\infty_c((0,\infty))$, require
   $v_i(R,k)\ge-\epsilon_i(R,k)$ eventually, with $\epsilon_i(R,k)\to0$
   and $v_i(R,k)$ converging to
   \[
   -\int k(s)k(t)
     \left(\iint\phi(y/R)\phi(x/R)
       g_4(-s-t,y-x)\,dx\,dy\right)ds\,dt .
   \]
   No finite-box exact positivity or simultaneous error rate over
   all smears is required.

These are read at fixed tests on the common subsequence. In
particular the error term and the energy in the Ward relation
cannot be changed after picking a band. The table is an input.
Identifying it with observables of the signed Pfaffian measure,
deriving their bounds and proving extraction for those actual
observables are remaining construction tasks.

## The reflection and sign deductions

[TimeGram](ChargeLimit/TimeGram.lean) applies the smooth quadratic
inequality to a signed combination and proves the finite expansion
using integrability on the product support. [TimeUnsmeared](ChargeLimit/TimeUnsmeared.lean)
shrinks each pulse to its positive center. The total times stay
strictly positive. This proves every finite Hankel inequality.

For any smooth compact normalized spatial shape,
[Autocorrelation](ChargeLimit/Autocorrelation.lean) and
[EvenWindow](ChargeLimit/EvenWindow.lean) give
$\chi(z)=\int\phi(y)\phi(y-z)\,dy$ and
$|\chi(z)-1|\le B|z|^2$ globally, via evenness and a Lipschitz
derivative. [ReflectedPair](ChargeLimit/ReflectedPair.lean) proves
the double-integral identity by Fubini. [CurrentReflection](ChargeLimit/CurrentReflection.lean)
gives exactly $R^3 A_R(s+t)$ for the negative reflected kernel.
The sign follows from inversion, and the power comes from the
unnormalized dilated profiles. [TimeOddJet](ChargeLimit/TimeOddJet.lean)
passes the regularity and size estimates to the time-odd part
without increasing the constants. [SeparatedSign](ChargeLimit/SeparatedSign.lean)
therefore applies the [flux theorem](SIGN.md) directly to $g_4$.

The flux $\Phi$ is defined by minus the limiting response on the
band $[1,2]$. Uniqueness of limits and the band error give the same
response $-\Phi$ on every band, and $2\alpha_i E_i\to\Phi$.
[FluxCalibration](ChargeLimit/FluxCalibration.lean) proves that
$\lim E_i<0$ would force $\Phi<0$. There is no upper bound on
$\alpha_i$ in this implication. This yields
[`Sources.sign`](ChargeLimit/SourceRows.lean), hence the original
[`Selection.Sign`](ChargeLimit/DeficitSign.lean).

## What survives the choice of displacement

For every countable family of offset schedules fixed in advance,
[`Sources.select`](ChargeLimit/CurrentSelection.lean) gives, at almost
every displacement, **one** increasing period sequence. It retains
bounded deficits, energies tending to zero and all the current
measurements for each schedule. [DiagonalRuns](ChargeLimit/DiagonalRuns.lean)
takes successive extractions and proves that the final diagonal
retains every eventual assertion on every preceding row. This
includes the limits at all smooth tests, without a countability
assumption on that test space. Different schedules can have
different limiting kernels.

With [`Upper`](ChargeLimit/SelectedFlux.lean), an eventual upper
bound on $\alpha$ on each deficit sublevel, every resulting flux
is zero. [`Measured.decay`](ChargeLimit/MeasuredSign.lean) also gives
the quantitative bound for the fixed spatial window when the side
term has the indicated finite jet. The upper bound serves only
the passage from zero energy to zero flux. The proof of the sign
and the common selection already work without it.

The signed family, the original single-grid conventions of the
[energy sign note](../overlap_adjoint_20261205/overlap_vacuum_energy_sign_dec25.md)
and those of the doubled article regulator must be distinguished
when instantiating these results. Theorems here do not establish
a transfer between those families.
