# From two real lattice insertions to the typed deficit

## 1. The finite derivative

Use [the original two ensembles](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcfd5ecebb8be62e4e0338986f94481a060ea11c/n1/research/overlap_adjoint_20261205/overlap_vacuum_energy_zero_dec26.md#L90-L111) at gluino mass zero
on the same lattice, with $n$ sites per side and real bare coupling $\beta$.
Write $A,P$ for the real parts in [`ratio`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcfd5ecebb8be62e4e0338986f94481a060ea11c/n1/research/lattice_gap_dag_20261229/LatticeDag/Energy.lean#L37-L47)
and $\rho_N=P/A$. Keep the [AP integral](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcfd5ecebb8be62e4e0338986f94481a060ea11c/n1/research/mass_gap_u01_finite_input_20261228/ActualFiniteSU2OverlapU01.lean#L168-L192) and
[magnetic lift, periodic Berezin functional and fundamental period](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcfd5ecebb8be62e4e0338986f94481a060ea11c/n1/research/lattice_gap_statement_20261229/LatticeGap/Xi/Ensemble.lean#L77-L134).
The magnetic integral still counts only $n^4$ sites.

Write $s=\sum_{x,\mu<\nu}\operatorname{tr}_{\mathbb R}U_{x,\mu\nu}/2$.
The [bare insertion](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcfd5ecebb8be62e4e0338986f94481a060ea11c/n1/research/overlap_adjoint_20261205/overlap_trace_action_dec26.md#L50-L60) with profile
one is $\mathsf P=6n^4-s$. Set $I_A,I_P$ equal to the real parts of the
same integrals with $\mathsf P$ inserted, without dividing. For each law
absorb the coupling-zero weight, including the collar, and the massless
fermion factor into $G$. Then the integrand is $\exp(\beta s)G$.
The action is continuous on the compact link space, hence bounded by some
$K$ at fixed $n$. For $|z-\beta|<1$ the derivative norm is bounded by
$K\exp((|\beta|+1)K)|G|$. Use [the exponential estimates](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcfd5ecebb8be62e4e0338986f94481a060ea11c/n1/research/reconstruction_leaves_20261230/Recon/Proof/Partition.lean#L19-L86)
with the original zero-coupling integrability theorems. Differentiation
under the integral and taking real parts give
$$
 \partial_\beta A=6n^4 A-I_A,\qquad
 \partial_\beta P=6n^4 P-I_P.
$$
These are [`plain_derivative` and `twisted_derivative`](ChargeCalibration/Ensembles.lean).
The constants cancel by the quotient rule. For $A\ne0$,
$$
 \partial_\beta\rho_N=-B_N,\qquad
 B_N=I_P/A-\rho_N I_A/A .
$$
This proves the bare-parameter identity behind
[Vacuum energy (14)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcfd5ecebb8be62e4e0338986f94481a060ea11c/n1/research/overlap_adjoint_20261205/overlap_vacuum_energy_zero_dec26.md#L419-L433) even at a zero of $P$.
The family supplies $A>0$ by [`ZA_eq`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcfd5ecebb8be62e4e0338986f94481a060ea11c/n1/research/lattice_gap_dag_20261229/LatticeDag/Energy/Family.lean#L197-L207).
Consequently [`finite_energy`](ChargeCalibration/LatticeEnergy.lean) gives
the exact DAG expression
$$
 e_N=\frac{3}{4\pi^2}\frac{B_N}{\rho_N d^4}
$$
for side $d$. Lean's `logDeriv` and division are totalized at zeros.
An ordinary logarithmic interpretation requires a nonzero ratio. We take
limits only at $\rho_N\to r>0$.

## 2. Which microscopic trace estimates would suffice

Fix an interior $\delta$ of one family and one period $i$.
Use [`CouplingRate S`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcfd5ecebb8be62e4e0338986f94481a060ea11c/n1/research/lattice_gap_dag_20261229/LatticeDag/Energy/Family.lean#L71-L74)
and the real restriction of $S.b$ to obtain differentiability of
$\beta_N(\delta)$. The lower secant bound of `fam.rate` holds on
the interval. Taking right slopes gives $v_N=\beta_N'(\delta)\ge b>0$
for all $i,N$ ([`speed_floor`](ChargeCalibration/Speed.lean)).
There is no use of an assembled model that already contains growth.

Here is a sufficient test on the actual words. At each cutoff of one
refinement choose the **same** $Q_{\mu\nu,N}$ in
[`polyDim 8`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcfd5ecebb8be62e4e0338986f94481a060ea11c/n1/research/lattice_gap_statement_20261229/LatticeGap/Fields.lean#L55-L70)
(canonical dimension at most four), real $x_N$ and scalar $b_N$ in
the two laws. Use the profile-one words
$$
 T_{\mu\nu,N}^{X}=a_N^4\sum_{x\ \mathrm{in\ one\ period}}
        \mathrm{polyAt}^{X}(a_N,U,x,Q_{\mu\nu,N}),\qquad X=A,P .
$$
[`Law`](ChargeCalibration/Law.lean) uses [`polyAt`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcfd5ecebb8be62e4e0338986f94481a060ea11c/n1/research/lattice_gap_statement_20261229/LatticeGap/Fields.lean#L171-L207)
and [`Magnetic.polyAt`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcfd5ecebb8be62e4e0338986f94481a060ea11c/n1/research/lattice_gap_statement_20261229/LatticeGap/Xi/Ensemble.lean#L150-L169)
at `Magnetic.embed x`. Coefficients and subtractions can depend on the cutoff.
The dimension restriction is a hypothesis on the stencil, not a proof
that the trace note supplies it. In each law take the real integral
divided by $A$ and denote the result by $w_X$. Put
$$
 \theta_X=w_X\left(\sum_\mu T_{\mu\mu,N}^{X}\right),\qquad
 E_X=w_X\left(-v_N\mathsf P_X-x_N\sum_\mu T_{\mu\mu,N}^{X}-b_N 1\right).
$$
The [remainder](ChargeCalibration/Stencil.lean) is defined on the
integrand. The finite identifications and linearity in
[`measure_both`](ChargeCalibration/Measurements.lean) give exactly
$$
 -v_N B_N=x_N(\theta_P-\rho_N\theta_A)+E_P-\rho_N E_A .
$$
Here $w_A(1)=1$ and $w_P(1)=\rho_N$ at this very cutoff. Using the
limiting ratio in the subtraction would leave an uncontrolled product
with a possibly divergent scalar.

[`LatticeTrace`](ChargeCalibration/LatticeTrace.lean) asks along that
refinement for
$$
 x_N+\tfrac{\pi^2}{3}v_N\to0,\quad E_A\to0,\quad E_P\to0,\quad
 w_P(T_{\mu\mu,N}^{P})-\rho_N w_A(T_{\mu\mu,N}^{A})\to\Re\Theta_{\mu\mu}.
$$
The profile-one trace expansion, removal of common scalars and limiting
coefficient are the outstanding physical uses of
[Trace (11)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcfd5ecebb8be62e4e0338986f94481a060ea11c/n1/research/overlap_adjoint_20261205/overlap_trace_action_dec26.md#L262-L286),
[its coefficient calculation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcfd5ecebb8be62e4e0338986f94481a060ea11c/n1/research/overlap_adjoint_20261205/overlap_trace_action_dec26.md#L513-L537)
and [the two-law comparison](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcfd5ecebb8be62e4e0338986f94481a060ea11c/n1/research/overlap_adjoint_20261205/overlap_vacuum_energy_zero_dec26.md#L419-L433).
If one starts with $x_N/v_N\to-\pi^2/3$, one also uses bounded $v_N$
to get the additive form assumed here. Separate decay of the residuals
after the common subtraction is a sufficient, possibly stronger test.
By these limits, with $T_N=\theta_P-\rho_N\theta_A$,
$v_N(B_N-(\pi^2/3)T_N)\to0$. Divide the absolute error by the **floor**
$b$. This proves [`sample_limit`](ChargeCalibration/ActionRows.lean),
$B_N\to(\pi^2/3)\sum_\mu\Re\Theta_{\mu\mu}$, even for oscillating speeds.

## 3. Same stress and same charge

At the fixed period take the cutoff limit first. A [`Cover`](ChargeCalibration/Contact.lean)
records the integrals $\chi_j$ of the pieces of a partition of unity,
$\sum_j\chi_j=V=d^4$, and both contact readings.
The AP contact for index $\mu$ must be $m\chi_j t^\mu$. In P the
complement of the plateau is an admissible test. Its reading vanishes
by conservation, and the original derivative is the negative of the
complement derivative. This use of the complement is specific to P
([Vacuum energy (10)–(12)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcfd5ecebb8be62e4e0338986f94481a060ea11c/n1/research/overlap_adjoint_20261205/overlap_vacuum_energy_zero_dec26.md#L372-L410)).
The [existing complement lemma](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcfd5ecebb8be62e4e0338986f94481a060ea11c/n1/research/mass_gap_u05_actual_sign_log_ratio_trace_20261229/OriginalU05PeriodicComplement851.lean)
gives contrast $-rmVt^\mu$ for each cover.

The quotient identification still required is that as the covers are
refined the same contrast tends to $\sum_\nu a\Theta_{\mu\nu}t^\nu$.
It includes removal of null and derivative terms and decay of the
comparison error. We leave it explicit in `ContactLimit`. The resulting
equality is multiplied on the right by $E$ from [free.md](free.md).
Half the Hilbert–Schmidt pairings with the four `GoT.tm` matrices are
their [dual coordinates](ChargeCalibration/Spin.lean). Their real
parts are taken **after** this pairing. With $a>0$ the coefficients are
real and [`stress_values`](ChargeCalibration/Stress.lean), using
[the U05 flux lemma](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcfd5ecebb8be62e4e0338986f94481a060ea11c/n1/research/mass_gap_u05_actual_sign_log_ratio_trace_20261229/OriginalU05CurrentFluxTrace851.lean),
gives $\Theta_{\mu\nu}=r(-m/a)V\delta_{\mu\nu}$. Hence
$$
 e=\frac{3}{4\pi^2}\frac{(\pi^2/3)4r(-m/a)V}{rV}=-m/a .
$$
[`Realized` and `energy_eq`](ChargeCalibration/Realization.lean) require
one strictly increasing refinement and one $\Theta$ shared by both tests.
The given energy limit is preserved on it. A fixed-period argument on
[a particular selection](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcfd5ecebb8be62e4e0338986f94481a060ea11c/n1/research/overlap_adjoint_20261205/overlap_flux_fixed_period_dec30.md#L50-L124)
does not establish this for all sequences below.

## 4. Quantifiers and normalization

Fix $S$ **with its own scalar** $w$, $n_0>0$, $M$ and an exponent cap
$\nu$. [`SmallCells`](ChargeCalibration/Source.lean) asks for each
$k\in\mathbb N$ for one table of constants, free readings, level $s$ and
tail with $\nu_k\le\nu$. Take $\ell=3^{-k}/2$ and $A_k=(n_0\ell)^4$.
The table must work for every period $i$, interior $\delta$, strictly
increasing cutoff sequence and pair of positive limits
$e^{-w} Z_A\to D$, $\rho_N\to r$. For each such pair supply $a,m$,
an [experiment](ChargeCalibration/Cell.lean) of weight
$\exp((H_{\rm note}+M+1)A_k)$ and `Realized` for those same numbers.
The hypotheses do not ask for an energy limit. Geometric fit, normalization
of levels and actual realization of the readings are obligations of a
physical supplier. In particular taking an arbitrary table of complex
numbers is not a derivation of the interacting inputs.

In [the source](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcfd5ecebb8be62e4e0338986f94481a060ea11c/n1/research/overlap_adjoint_20261205/overlap_vacuum_energy_zero_dec26.md#L509-L517) $H_{\rm note}=M-\log D/(n_0d)^4$.
In [`LimitsAt`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcfd5ecebb8be62e4e0338986f94481a060ea11c/n1/research/lattice_gap_dag_20261229/LatticeDag/Energy/Family.lean#L82-L93)
$D=\exp(-d^4H)$, so $H_{\rm note}=M+H/n_0^4$.
The real AP half of [`PartitionBound`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcfd5ecebb8be62e4e0338986f94481a060ea11c/n1/research/lattice_gap_dag_20261229/LatticeDag/Split/Partition.lean#L49-L58)
gives $D\le\exp(Bd^4)$, hence $H\ge-B$.
Set $M'=\max(0,M,B/n_0^4)$. [`Enlarge`](ChargeCalibration/Enlarge.lean)
transports the **same** experiment to the larger weight with $M'$ in
both places. The prices multiplying the old positive weight are
nonnegative by their norm inequalities. [`Deficit`](ChargeCalibration/Deficit.lean)
now gives $M'+H/n_0^4\ge0$.

Given $\eta>0$ set $\eta'=\eta n_0^4$. Apply the
[existing cell choice](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcfd5ecebb8be62e4e0338986f94481a060ea11c/n1/research/mass_gap_u05_actual_energy_deficit_selection_20261229/OriginalU05ShrinkCell851.lean)
to get $(1+\nu)A_k\le\eta'$. Only now select that cell's data and $q_0$.
The [calibration](calibration.md) gives $a>0$, so the preceding stress
calculation applies. With $P,c,z,C$ of that cell, one admissible constant is
$$
 C_\eta=\frac{C}{|z|c}\,P^{\nu_k}
         \exp((M'+1)\eta')\exp(M'\eta').
$$
Indeed $\exp((M'+H/n_0^4)\eta')=\exp(M'\eta')\exp(\eta H)$.
Thus [`energyGrowth`](ChargeCalibration/Growth.lean) gives
$|e|\le C_\eta\exp(\eta H)$ with one constant before the period,
coupling, sequence, $H,r,e$. There is no assertion of a closed leaf.
