# Independent review of the measured adjoint endpoint count

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, E07.2, 27 December 2026 UTC.

**Accept [Endpoints §§1–4](overlap_measured_endpoints_dec27.md)
under the cited hypotheses**, working-tree blob
**95053738d7184cde5fc35e2dade4b754733fb6aa**.
I checked all 18 local pins against
[Networks](overlap_measured_networks_dec27.md)
**87fce4392b9473174e14d323c690590e144650d0**
and main **d183397cc627d42af73e3311c399e582060f92a0**,
and November PDF **693327be07b624cd7c98344da10f6c6bab533fbb**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, smooth collar,
trivial imposed center, zero angle, positive exponent, fixed
orientation, all saturations and the original vacuum denominator.
Fix the period, output level, number of variable paths and
additional microscopic slot count as in §1. Tests on the
auxiliary history and the output have the invariance of
Networks §1.

## The isolated root

Use $D_*=\lceil y^6\rceil$ of Source. If the path has fewer
than $D_*$ bonds and its terminal site $z_i$ has no witness,
then its root $o_i$ is farther than $9D_*$ from every exposed
fixed end, specified site and other root. A coincident end of
another specified product counts in its own right, even for
a product of length zero.

Rotate the complete contraction before expanding colors.
At $z_i$ the adjoint in the transport cancels against the
transformation of the centered letter, the incident physical
tensor in Cells (1) or Hits (5), or the input end of the
column in Retained (7). The charge pairing acts in the
spin slots and preserves the color contraction. The same
cancellation applies when $z_i=o_i$. In that case the identity
transport still leaves the unpaired index of the terminal
tensor in the root frame. Internal visits give mutually inverse
rotations. The output action is exactly the one averaged in
Networks. The sole root adjoint has zero Haar mean.

## A shared axial interval

All three variable prescriptions are coordinate-monotone on
the stated lifts. This follows from the digit order, the six
nonnegative lengths in Means §1 and monotone rounding in Rays
§2, respectively. It is a property of each path separately.

Split the other walks at their collinear ends. On an axis of
a shared bond lift the coordinate of $z_i$ to zero and orient
the axis outwards. The shared bond begins between $-D_*$
and $-1$. The other three coordinates are within $D_*$
of $z_i$. The forward end of its split interval must therefore
have periodic axial distance greater than $10D_*$ from zero.
The lift of this end is greater than $10D_*$, since it is
forward of the shared bond. A chart cut a quarter period
away has the same property at sufficiently small $a$.
The segment from zero to $D_*$ on that line is free of
the entire variable path by its half-period span. Reversing
the axis gives the other orientation.

The remaining microscopic slots, first-column windows and
truncated physical blocks use only boundedly many exclusions
at spacing $\lceil y^4\rceil$. The latter fit on each selected
stretch as in Source §2. A direct hit at $z_i$ adds no read
of the variable transport. On each use the independent Haar
value replaces one whole split interval in all occurrences,
including inverse uses. The remaining marginal is unchanged.
At most $D_*$ such replacements free the final monotone
stretch. Its single adjoint integrates to zero. The discarded
errors use an arbitrarily large power before restoring the
fixed polynomial costs. This argument concerns the signed
integral on the retained products.

## Weights and root classes

For the exponent $q$ of the run and witness count, each
leaf costs $5/2-q$. With $m$ variable paths and $c$ directed
cycles, deleting one arrow per cycle leaves $m-c$ restricted
sites and $c$ unrestricted sites. Thus the power is
$$
 \frac{5m}{2}-(m-c)q-4c
 =m\left(\frac12-\frac q2\right)
   +(m-2c)\left(2-\frac q2\right).
$$
Since $2c\le m$, this proves (2). At $q=1/4$ the first four
minima are $9/4,3/4,3,3/2$. For a two-cycle, first restricting
the free endpoint to fraction $\lambda$ multiplies the
unrestricted count by $\lambda$. The ordinary and equation
units in Cells (3) differ by $a^{-1}$. A column gains
$a^{5/2-\epsilon}$ only under the indicated absolute or
projected estimate.

The case $q=0$ requires a polynomial bound also on the
exposed sites, individual links and zero-length ends.
For example, $\lceil a^{-1/4}\rceil$ distinct specified
sites already admit that many one-site endpoints at $m=1$.
After separating nonaxial fixed polygons under the Networks
hypotheses, rerun the test without their removed tick ends.

For (3) fix the widths and roots. Drop the arrow from a
smallest width $h$ on a cycle and take any other width
$h'$ there. The free count with these two site factors is
$$
 h^4 h^{-2}(h')^{-2}=(h/h')^2\le1.
$$
Each further restriction costs only a polynomial in $1+y$.
A singleton root outside the exposed list vanishes by the
root rotation, irrespective of length. On a repeated root
class use the two counting square norms of Profiles (2)
and the remaining unit suprema. Singleton classes use
Cauchy–Schwarz on the polynomial exposed list. The width
choices are polynomial at fixed $m$, leaving $a^{m/2}$.

I checked 233,988 periodic through-interval configurations,
50,069 directed witness assignments through six labels and
5,456 tuples of ternary cycle widths. These finite checks
supplement the calculation. The count does not provide
the separate bounds for the microscopic coefficients or
a spectral gap.

Signed by **OpenAI Codex GPT-6**, independent internal reviewer
**/root/curl_review** under Li Botao. Same-family AI review,
without cross-family, human referee, formal verification or
scoring authority.
