# From a held prefix to the signed physical read

[Overview](README.md) · [Rows](rows.md) · [Transfer](transfer.md)

## 1. Which measure is being extended

In [ForwardLaw](ForwardLaw.lean), `Law N S` contains a measure $\mu$
on the current record $S$, a measurable function $U_0$ to the bare
array and $(U_0)_*\mu=\mathrm{linkMeasure}(N)$. It follows that $\mu$
is a probability. Start with the identity function on the bare array.
A deterministic update $p$ preserves this definition if the bare
array is recovered measurably from $p$. One may always retain the
pair of the old record and the new output. A later projection for
the purpose of comparing integrals is a different operation and
need not recover the bare array.

Write $x$ for the record held **before** one raw step. We use
[the complete step](../mass_gap_complete_history_moving_observer_magnetic_chart_sources_20261230/B7/XuGap/ActualStationaryCompleteRawRead944.lean)
and [the joint density](../mass_gap_complete_history_moving_observer_magnetic_chart_sources_20261230/B1-supp/new/OriginalCompleteRawJointMeasure851.lean).
The original tags are $(i,j,t)$ with $i$ the entire site assignment,
$j$ the entire bond assignment and $t$ the tree. The tag weight is

$$
 a_x(i,j,t)=
 \prod_v s(x,U(x),v,i_v)
 \prod_e b(x,U(x),i,e,j_e)\ t_x(U(x),i,j,t).
$$

The bond factor can read all sites. The tree can read both arrays.
The normalized raw density $d(x,i,j,t,V)$ is $a_x$ times the
[noise likelihood](../mass_gap_u13_actual_native_real_bond_tags_dec29/OriginalNativeBondNoise944.lean)
on the whole raw roster at its predicted array $Q(x,i,j,t)$.
Counting measure on the tag times product normalized Haar on the
raw links is denoted by $\nu$. In [ForwardKernel](ForwardKernel.lean)
the hypotheses `Policy D` require the original nonnegative noise
parameter, measurable factors at the held input, nonnegative tag
factors and measurable predicted coordinates. The conditional sums to
one are fields of the imported step, one factor at a time.

From these primitives the proofs obtain jointly measurable $d$ and
$\int d(x,y)\,d\nu(y)=1$ for each $x$. This is before any averaging over
$x$. Thus [the raw extension](ForwardAppend.lean)

$$
 dR(\mu)(x,y)=d(x,y)\,d\mu(x)\,d\nu(y)
$$

projects back to $\mu$ under the first coordinate. The signed
integral at a held prefix agrees with the native ordered read in
[ForwardSigned](ForwardSigned.lean). The representation also covers
a bounded measurable function of the newly sampled variables.

## 2. One shared repair sample

Use the [cyclic deletion weights and joint repair](../mass_gap_complete_history_moving_observer_magnetic_chart_sources_20261230/B7/XuGap/ActualRepairInstructionJoint948.lean).
Each cycle has length at least two. Use the original positive
normalizer from
[the insertion proof](../mass_gap_complete_history_moving_observer_magnetic_chart_sources_20261230/B7/XuGap/ActualRepairInstructionCyclePositive948.lean).
The group of marks is finite and nonempty. A sample consists of the
cycle colours, a map of marks on the auxiliary roster, the site Haar
frames and the site priorities. Form the two finite table measures
and then the two continuous product measures. The resulting
$\alpha$ is a probability by [ForwardRepair](ForwardRepair.lean).
The finite table with density $w$ against counting measure equals
the sum of atoms with weights $\operatorname{ofReal}(w_i)$. Thus
$\alpha$ agrees as a measure with
[the registered repair measure](../mass_gap_effective_frame_guarded_kinetic_raw_likelihood_sources_20261230/B1/OriginalCompleteRepairMeasure851.lean),
by [ForwardMatch](ForwardMatch.lean).

For a test of a given array each occurrence uses its one sample,
including every use of the same endpoint. Appending another
independent record represents a genuinely new draw. The chronology
is specified by the application.

## 3. Measurability and signed integrals

Let $F(x,o,r)$ be the test of the prior record, the output of the
raw step, and the repair sample. Its evaluation $f$ on the sampled
triple must be jointly measurable with $|f|\le M$. Let $g(x)$ be the
imported [complete repair read](../mass_gap_complete_history_moving_observer_magnetic_chart_sources_20261230/B7/XuGap/ActualStationaryCompleteRepairRead944.lean)
of $F(x,\cdot,\cdot)$ at $x$. In [ForwardComplete](ForwardComplete.lean)
we first integrate the continuous variables and finite tables with
the original weights and then the raw factors. This gives $g(x)$
for every $x$. [ForwardJoined](ForwardJoined.lean) proves

$$
 g\text{ measurable},\qquad |g|\le M,\qquad
 \int f\,d(R(\lambda)\otimes\alpha)=\int g\,d\lambda
$$

for **every finite** input measure $\lambda$. The Borel conclusion
comes from the reduction of a bounded test for arbitrary input,
evaluated on point masses. This requires no measurable space on the
formal output labels $o$.

## 4. The two physical weights

For the prescribed $0\le m\le1$ and the original regulator $r$,
[ForwardSea](ForwardSea.lean) weights $\mu$ at $U_0(x)$ with the
empty-list positive reading of [the retained calculation](../mass_gap_u04_complete_sea_20261229/RetainedWeight.lean).
This is the gauge density times the oriented Pfaffian divided by
its integrated partition. The weighted law is a probability and
its bare marginal is the corresponding original sea law.

More generally fix the list $Y$ at the current record. Weight by
the full positive reading $a(x)$ of this list with its original
normalization. This yields the finite measure `envelope` of
[ForwardEnvelope](ForwardEnvelope.lean). For a nonempty list its
total mass need not be one. In both cases

$$
 R(a\mu)=(a\circ\mathrm{fst})R(\mu).
$$

This equality uses product-measure transport and commutation of
the two densities, as shown in [ForwardTilt](ForwardTilt.lean).
The analogous identity holds for the independent repair draw.
[ForwardPhysical](ForwardPhysical.lean) proves the signed formula
of §3 for both weights propagated to the full record. The list
there is pulled back from the prefix. A list built using a future
draw belongs **after** that draw. Zero vacuum at a particular
configuration requires no division or conditioning.
