# Absolute bounds for the complement of a microscopic contact

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2 and E08.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input main **69a9c3eab7700f10493b1e5977ad4121e30aac9e**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center and zero angle. Keep the positive exponent,
fixed orientation, all saturations and original single denominator.
Use the hypotheses of the cited adjoint estimates, including those of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

Use the physical sources of the following estimates. We need a bound on the other positions under a multiplier of the original links. A bound after projection to the measured graph alone would lose the multiplier.

* [Ordinary](overlap_joint_schedule_ordinary_dec26.md)
  **661f48fbbcb25b807c71b6268f17e5e6370aefa1**.
* [Complete](overlap_division_retained_dec24.md)
  **59e21bc5fe4d4585840a014a9160bcfbcc16b8d2**.
* [Square](overlap_division_square_dec24.md)
  **d9abbdc1ba3f43b8fa719d4d302433128f12b480**.
* [Retained](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Profiles](overlap_division_profiles_dec24.md)
  **4944a3e51a6941f607060b420a0d189d982d270e**.
* [Table](overlap_joint_schedule_table_dec26.md)
  **e740066ac9bbe1c41b68ec70286c9397fefc5486**.
* [Contacts](overlap_joint_schedule_contacts_dec26.md)
  **24bc7c181e95df09246f538a18e4f703027665f6**.
* [Local](overlap_joint_schedule_local_dec26.md)
  **b2fa9955f2a05b98345fa2e6112b989148dfae21**.
* [Networks](overlap_measured_networks_dec27.md)
  **87fce4392b9473174e14d323c690590e144650d0**.
* [Endpoint](overlap_measured_endpoints_dec27.md)
  **95053738d7184cde5fc35e2dade4b754733fb6aa**.
* [LocalRead](overlap_local_ward_readings_dec28.md)
  **e90368c5a4c856c79242d5b5336c6ac79f386690**.
* [Count](overlap_local_ward_count_dec28.md)
  **6fe99629fe49e47eff333bb7e856a4a6966047c8**.
* [CPaths](overlap_local_ward_curvature_paths_dec28.md)
  **151334623f3acf48507d995828297f12dbb144bb**.
* [CPairs](overlap_local_ward_curvature_pairs_dec28.md)
  **d822a111342b8fb3abadd5dc4c1e28337bb57624**.
* [Hybrid](overlap_original_current_hybrid_dec27.md)
  **447ccfffabbbf4103f96167ce1f398de064e2c30**.
* [Products](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Schedule](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Widths](overlap_division_widths_dec25.md)
  **9bf16fb3d6a8b0ed05467a775553da470bc5698c**.

## 1. The original law with extra curvature factors

Fix physical period $d$ and retained level $t$.
Use fine spacing $a=a_N$, running parameter $y=x_N$,
original link weight with the actual conditional
gauge draws $d\mu$ and vacuum $\mathcal Z$ of
Retained §1. The number of positions is fixed.
Use the original elementary rows in Table §1,
with the bounds of Schedule §5, all sixteen local
columns and the independent even clover sums in
CPaths (1). Below $Y$ is a product of components of
these sums, with the empty product allowed. Their
deterministic profiles are bounded. Graph tests
will be inserted last.

For the ordered list $I$ of elementary equation and
ordinary labels take the coefficient $[\cdot]_I$
in Contacts (1), retaining all output variables in
exterior Hilbert norm. There $T$ is the unmarked
centered output, $Z_{\rm c}$ is the scalar exponential
of the true mixed and common birth entries and
$\widetilde{\mathcal Y}$ includes the output
incidences. We have
$$
 \boxed{\begin{aligned}
  \mathcal Z^{-1}\int |Y|\,
     \|[\widetilde{\mathcal Y}-Z_{\rm c}T]_I\|\,d\mu
                                &\le C_{I,t,d}a^{1/100},\\
  \mathcal Z^{-1}\int |Y|\,
     \|[\widetilde{\mathcal Y}]_I\|\,d\mu
                                &\le C_{I,t,d}.
 \end{aligned}}                                                     \tag{1}
$$
Constants allow the fixed number and cells of the
clovers. The same bounds hold on omitting the
output incidences in the choices of Contacts §3.
In particular after taking this norm one may insert
any scalar of modulus at most one on the whole
history. This last assertion is an inequality. It
does not identify the limit of a coefficient observed
in that way.

## 2. A weighted positive evaluation

First take the centered ordinary list $I$ alone,
without the added noise, with rows $\sqrt a\, v_i^T$
of Ordinary §1. Take a chiral component on each row.
Let $T_{I,t}$ be its full centered output, including
the output slots of the spin-blind column $B_t$.
For every subset $A$ take the nonnegative number
$P_t(A)$ of Complete (1). Its pair on each label
in $A$ consists of that row and its conjugate
multiplied by $J_{\rm spin}$ with the chiral sign
of Square (1). It uses the sum over all subsets
of complete output lines. In particular
$$
        P_t(\varnothing)=\|T\|,\qquad
        d|\rho_t|=\|T\|\,d\mu/\mathcal Z
$$
by the empty instance of Complete (1).

For any integer $k\ge0$,
$$
  \mathcal Z^{-1}\int |Y|^{2k}P_t(A)\,d\mu
      \le C_{I,t,d,k}
       \begin{cases}
         1 & A=\varnothing,\\
         a^{1/20} & A\ne\varnothing .
       \end{cases}                                                 \tag{2}
$$
To prove it, use the *linear* output evaluation
$\xi_t$ of Ordinary (2) on the paired list in the
given order. It has norm $2^{3V_t}$ for $V_t$ sites
and is gauge invariant. Indeed at each site and
chirality its terms are the exterior exponential
of the signed two-spin pairing summed over the
three colors, using the invariant color metric.
The independent real adjoint rotations at those
sites preserve it. Thus the invariant projection
of Networks §1 leaves the integral unchanged.
In $|Y|^{2k}$ use $k$ copies of the product and
$k$ of its conjugate on these **same** draws.
Repeated cells, paths and profiles are permitted.
Conjugation on each clover leaves a real transport
and replaces the test by its conjugate.

For $A\ne\varnothing$ take the term with every
ordinary coordinate from the centered slots,
no scalar pairing, no output multiplication and
no microscopic Ward row in CPaths (2). All
$2|A|$ entries there are unpaired in its sense.
In particular a complete line here does not
mean an elementary scalar contact there.
Here are the output conditions in this use.
The endpoint estimate of Endpoint §1 and
root rotations use invariance of $\xi_t$.
The counts in CPaths (3)–(5) allow the
repeated paths of a row and its partner.
At fixed path sites the bound used at the
end of CPaths §3 is Retained (1) for the
remaining original sites with no event, or
LocalRead (1) for a remaining local list,
tested in output norm. Thus each uses at
most the fixed extra cost $2^{3V_t}$.
No measurement of those output lines has
been added to the path graph. This proves
the second bound, including the case with
only local rows. For $A=\varnothing$ the
same argument removes the positions without
reciprocal clover pairs. Use CPairs §§1–2
on the other positions. After the pair
reductions the remaining averages differ
from their original means in $L^2(|\rho_t|)$
by at most $C_{t,d}a^{5/4}$ by Local (3).
There are only fixed polynomial factors in
$1+y$ in this replacement. Each connector
has norm one, CPairs (1),(6) are bounded
and Retained (1) bounds the total mass of
$|\rho_t|$. This proves the first bound.
Here every estimate of a signed integral
was taken **before** passing to the
nonnegative left side of (2).

For nonempty $I$, Complete (2) with unit
multiplier and (2) at $k=0$ give
$$
                 \mathcal Z^{-1}\int\|T_{I,t}\|\,d\mu
                               \le C_{I,t,d}a^{1/40}.
$$
Indeed at least one of $A,I\setminus A$ is
nonempty. The same two steps with multiplier
$|Y|^2$ give the same power for that weighted
integral. By Cauchy–Schwarz with measure
$\|T_{I,t}\|d\mu/\mathcal Z$,
$$
        \mathcal Z^{-1}\int |Y|\,\|T_{I,t}\|\,d\mu
                            \le C_{I,t,d}a^{1/40}.                 \tag{3}
$$
No division by the empty selection of an
output or by a Pfaffian occurred. Summing over
the finitely many chiral components gives (3)
for the original list. In particular the
statement retains the contributions supported
only on a rank defect.

## 3. The mixed terms

Use exactly Contacts (1), including both half
forms and the original combined equation
subtraction. For a fixed list of $b$ elementary
labels take $\delta=1/(1000(b+2))$ in Contacts
(3). At most $b$ incidences with an equation
can cost $C a^{-\delta}$ each. An ordinary
incidence with the output and the output
two-form each cost $C a^{1-\delta}$, the
latter also for its exponential minus one.
All unaltered scalar entries have a pointwise
bound polynomial in $1+y$ by Contacts §2.
The additional ordinary fine two-form has
a factor $a$ beyond that bound.

In terms with a nonempty centered list use
(3) on that list. Every output multiplication
is an exterior multiplication of norm at
most the row norm, regardless of order.
The resulting estimate is a polynomial in
$1+y$ times $C a^{1/40-b\delta}$. With just
$T$ and a fine two-form, ordinary output
incidence or output two-form, use the empty
case of (2) and Cauchy–Schwarz. The power is
at least $1-(b+1)\delta$.

It remains to handle terms with only equation
incidences multiplying $Z_{\rm c}T$. If
$e=F_i C^{-1}B_t^T$ is one such row for the
equation $F_i=a^{-1/2}v_i^T$ and charge
matrix $C$, use the output source $\zeta$.
Contacts §2 proves
$$
             \mathcal Z^{-1}\int
                     \|(e\zeta)T\|\,d\mu\le C_{I,t,d}a^{4/5}.
$$
With weight $|Y|^2$ the same integral is at
most $C a^{-\delta}$ by the pointwise bound
on $e$ and (2). Hence
$$
          \mathcal Z^{-1}\int
             |Y|\|(e\zeta)T\|\,d\mu
                           \le C_{I,t,d}a^{2/5-\delta/2}.           \tag{4}
$$
Apply (4) once with the other rows outside
its norm. This uses the whole alternating
product of that row with $T$, as required in
Contacts. Each resulting exponent exceeds
$1/100$ with room for the fixed polynomial
loss, since $1+y$ grows at most linearly in
$1+|\log a|$ by Networks §1. This proves
the first inequality of (1).

Finally Table (1) bounds each true mixed
or birth entry in every fixed finite
$L^p(|\rho_t|)$, $p\ge1$. Use (2) on
$|Y|^2$, then Hölder on each product of
entries in $[Z_{\rm c}]_I$. This proves
the second inequality. Gauge averages of
Widths (1) have bounded absolute site sum.
Fixed graph readings, also bounded Borel
coefficients of the rows at fixed widths,
use the expansion in Schedule §5. Physical
operators at the retained start use their
bounds at fixed $t,d$ in Products (12) and
Hybrid §4 after (1). All constants here
precede multiplication by any further
bounded function. They do not depend on
the number of widths in a square budget.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
