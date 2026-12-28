# Multipliers beside one unpaired microscopic coordinate

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input main **d183397cc627d42af73e3311c399e582060f92a0**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center and zero angle. Keep the positive exponent,
fixed orientation, all saturations and original single denominator.
Use the hypotheses of the cited adjoint estimates, including those of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

Keep the fixed output level and period of Nested, the actual unmarked measure and all assumptions of Odd. We allow the ray additions of Table.

* [Nested](overlap_measured_nested_dec27.md)
  **907afb36d315d9771b3f07f3d11f3f81864091a0**.
* [RayWard](overlap_measured_rays_dec27.md)
  **d53fcc5eb5320dcacf0f04fe59bc8a1c1563ffb1**.
* [Networks](overlap_measured_networks_dec27.md)
  **87fce4392b9473174e14d323c690590e144650d0**.
* [Endpoint](overlap_measured_endpoints_dec27.md)
  **95053738d7184cde5fc35e2dade4b754733fb6aa**.
* [Odd](overlap_equation_odd_dec27.md)
  **eb2617f87a52fc28c5c80def4ffeed5c94dbc218**.
* [Hits](overlap_equation_hits_dec27.md)
  **aaa6602a288cf37a07038f4ee8e9718a9e2f71b0**.
* [Pairs](overlap_microscopic_marks_paired_dec26.md)
  **ab01574607e252b655977924dda45d43c00c6ace**.
* [Block](overlap_reconstruction_tied_dec27.md)
  **044669d66363ac6297c56219124327b2c4d32600**.
* [Gauge](overlap_reconstruction_gauge_dec27.md)
  **fb0e5f8981cf2e1048ae598790fa05f0cf3d3c9a**.
* [Retained](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Averages](overlap_reconstruction_averages_dec27.md)
  **1f1bea2ee7e6304f2bd9331ce4772bb3f89e8c82**.
* [Table](overlap_joint_schedule_table_dec26.md)
  **e740066ac9bbe1c41b68ec70286c9397fefc5486**.
* [Contacts](overlap_joint_schedule_contacts_dec26.md)
  **24bc7c181e95df09246f538a18e4f703027665f6**.
* [Reading](overlap_division_variation_dec24.md)
  **f6e9d24b8419e44b639dad8bb11cff2326f6cebb**.
* [Source](overlap_coincident_marks_source_dec26.md)
  **4a7b02bd999b354ad9bae84ba4b2abece8858b4b**.
* [Step](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Local](overlap_joint_schedule_local_dec26.md)
  **b2fa9955f2a05b98345fa2e6112b989148dfae21**.
* [LocalBasis](overlap_spectrum_moments_dec25.md)
  **3ba214df5fb8784b392252b6ff4ea6bbcd7d7dc8**.
* [Widths](overlap_division_widths_dec25.md)
  **9bf16fb3d6a8b0ed05467a775553da470bc5698c**.
* [Schedule](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Graph](overlap_microscopic_marks_graph_dec26.md)
  **634e9b24acb79b9589793c1cc9b97306c9a27d8e**.

## 1. A weighted bound on the original histories

Let $a=a_N$, $M=a_0/a$, $y=x_N$ and
$V_N=(d/a)^4$ on the selected period $d$
at fixed $t$. Use the full output $T_{i,t}$
of Retained with one original centered
coordinate $i$, and put
$d|\rho_t|=\|T_{\varnothing,t}\|\,d\mu/\mathcal Z$,
where $d\mu$ includes the actual conditional
histories and $\mathcal Z$ is the vacuum.
Let $Y$ be a scalar multiplier of finite
second moment in this latter measure,
**common** to all translates. At a fixed spin,
color and relative offset, with any subset
of the translations,
$$
 \boxed{\displaystyle
 \frac1{V_N\mathcal Z}
 \sum_{\substack{u\\\mathrm{translations}}}
         \int |Y|\,\|T_{i+u,t}\|\,d\mu
       \le C_\delta M^{-3/2} e^{C_\delta y^\delta}
                       \|Y\|_{L^2(|\rho_t|)}\quad(\delta>0).}       \tag{1}
$$
Other bounded factors with translate-dependent
coefficients can be estimated by their common
envelope. This permits different tests of the
measured products for every placement.

Indeed let $P_t(i+u)$ be the nonnegative
reading of the prescribed microscopic pair
in Pairs §2, with its chirality sign and
complete output reading. In Block (2) at
one original coordinate the two assignments
give the pointwise bound
$$
      \|T_{i+u,t}\|
        \le 2\sqrt{P_t(i+u)P_t(\varnothing)},\qquad
      P_t(\varnothing)=\|T_{\varnothing,t}\|,
$$
using Reading (2) on the unmarked ket.
The proof of Odd (1)–(2), at the end of
its §2 **before** the square root, gives
$$
 \frac1{V_N\mathcal Z}\!
    \sum_{\substack{u\\\mathrm{translations}}}
          \int P_t(i+u)\,d\mu
                       \le C_\delta M^{-3}e^{C_\delta y^\delta}.
$$
Use no events, zero lengths and one coordinate.
Nonnegativity permits enlargement to the three
colors of that pair. The first-step residue
count is absorbed by Step (3). Apply
Cauchy–Schwarz on the histories and translates,
putting $|Y|^2$ on the **empty** reading. This
gives (1) on all strata, without conditioning
on a nonzero scalar coefficient.

## 2. Which multipliers have small second moment

Let $h'$ be the first ternary width in fine
units at least $y^{20}$. It divides the moving
width $h$ of Graph and the ratio $a_t/a$
eventually. In the scalar product (2) of
Nested, take any fixed coefficient, including
the gauge averages of Nested §1. Denote the
result by $Y_0$. Obtain $Y_1$ by these operations.

1. Remove the ordinary fine half form. Use
   Table for every mixed entry and keep the
   births.
2. In a tree connector with smaller width
   below $h'$, keep only equal corners with
   their identity and spin signs. This applies
   to mixed and birth entries.
3. For a gauge average below $h'$ use its
   original unmarked mean. Keep all others
   on their actual stencil products.

Then
$$
          \|Y_0-Y_1\|_{L^2(|\rho_t|)}
                       \le C_{t,d} e^{-c y^{1/5}\log y}.            \tag{2}
$$
The same bound permits any additional
polynomial in $y$ in the envelopes with
a corresponding change in $c$. In (2) every
individual pair and every average has a
uniform pointwise bound by Nested §2.
It suffices to replace the factors separately.
The last half form has error $O(a)$.

For an unequal-corner connector in item 2
rotate independently at the smaller roots
off the larger grid. The measure $|\rho_t|$
is invariant by covariance and the Hilbert
norm. On this part, each summand with smaller
corner $v$ is centered at precisely its own
rotation after cancellation on the interior.
No unequal smaller corner is on the larger
grid by alignment. A smaller side $b$ gives
absolute bound $C(ab)^4$ per smaller cell
including the possible birth factor. Thus
the squared cost is at most
$$
                C(d/(ab))^4 (ab)^8\le C_d (ah')^4 .
$$
This is just the finite-cutoff rotation
estimate of Schedule §3, prior to any
additional bounded multiplier. Item 3 uses
Gauge (2) with the empty list and $B=21$.
The first moment bound there implies the
second by the uniform value bounds. A square
root only changes $c$.

For item 1 it remains to justify the faster
rate in (2) for all the mixed pairs. We use
the geometry of Nested §4 and RayWard. In
the squared $L^2(|\rho_t|)$ norm of an entry
difference expand both ordered sums, with
the conjugate entry in the second. Fix its
site first. Its two paths, or a comparison
connector, are now a fixed list. Counting
their absolute site envelopes costs a
constant after summing the second site.
Read $|\rho_t|$ by the fixed complete-line
functional of Reading (2). Thus any free
$D_*=\lceil y^6\rceil$ stretch of a single
adjoint can be used in Source §2 with
arbitrary power accuracy, at full rank
and at deficient rank.

For two grid tags the proof of Nested §4
gives the exceptional fine volume at most
$C(1+y)^C a^{1/4}$, uniformly in the second
site. The identical tree entries need no
comparison. On the kept sites either the
two entries agree pointwise or the actual
one has a free stretch with zero adjoint
Haar mean and the comparison one is zero.
For a ray paired with a grid or a distinct
anchor use RayWard (1) at $X'=X$. Its
exceptional volume is at most $C(1+y)^C a^2$
also against a second pair of rays. A common
anchor gives exact identity. Counting the
exceptional sets in absolute value and using
Retained (1) gives a squared cost at most
$C(1+y)^C a^{1/4}$. This proves (2).
In particular we have not brought the
inverse power of $y$ in Table (1) across an
unrestricted subexponential loss.

## 3. Use at the double hit

In the term $\nu_2$ of Nested allow also
all the rays there. At a fixed assignment
of the two equations the coefficient of the
other slots is exactly $Y_0$, with the fixed
permutation. In the notation of Hits §3,
at a fixed relative offset of the remaining
coordinate use $Y=Y_0-Y_1$ in (1). The
absolute envelopes of the differentiated
block chains are summable at these offsets.
The common root restriction, spin profiles,
the two hit paths and any additional
bounded test can all be taken in absolute
value on that estimate. The resulting
coefficient error is bounded by
$$
 C_\delta a^3 M^{1/2} V_N M^{-3/2}
   \exp(C_\delta y^\delta-c y^{1/5}\log y)
                     \le C' e^{-c' y^{1/5}\log y}                 \tag{3}
$$
by taking $0<\delta<1/5$. In particular
one may now fix the positions in $Y_1$.
Apart from constants it reads only a
polynomial number of straight runs on
the $h'$ grid, with a bounded absolute
weight sum. A tree connector above that
width has at most $C(1+y)$ runs by the
actual digit count in Table §2. There is
no requirement of separation of the
original multipliers from the double hit.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
