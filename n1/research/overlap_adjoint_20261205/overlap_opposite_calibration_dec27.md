# Calibrating the projected gluino equation on opposite spin measurements

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E10.2, E08.2 and E12.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input **bab1695dda617bdc19b150f3987025884390ce2c**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**,
Proposition 118.6 and Lemma 118.7, pp. 954–955, for the
shared substitutions. Assume the estimates of §§7–16 and
118–120 used in the cited adjoint inputs. Use the selected
massless four-axis antiperiodic SU(2) adjoint Majorana
half-overlap, periodic fundamental links, angle zero,
trivial imposed center, original vacuum and all saturations.
Take the cutoff limit at fixed selected period first.

* [Projection (1)–(7)](overlap_curvature_projection_dec27.md)
  **dc0b08dd826d19f136e698d31c973742f24b7e44**.
* [Measurements (1)–(11), §5](overlap_current_measurements_dec27.md)
  **b97b4bca6c82e024262daf4311b9ee9956e04611**.
* [Curvature (1)–(8)](overlap_passive_curvature_dec27.md)
  **7ce1679bad01e2211930aac400b32fdef6694718**.
* [Charge §§1–4](overlap_schedule_charge_equivariance_dec27.md)
  **774f7d196de902755b396a1c8f978bb5ead849b0**.
* [Breaking (15)–(17)](overlap_schedule_breaking_dec26.md)
  **0992360b2935d173f30409d694a615f25f76e188**.
* [Reflection (12)–(14), §5](overlap_schedule_reflection_dec26.md)
  **beb174559c379ad9e4ffc9b8e89671e49aeee1ba**.
* [Products (2)–(12)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Columns (1)–(8)](overlap_schedule_columns_dec26.md)
  **0af3494e8e99bbc22130965f8848da43fbe0af50**.
* [Limits (1)–(8)](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.
* [Short (3)–(9), Theorems 1 and 3](overlap_schedule_short_distance_dec26.md)
  **405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2**.
* [Fields (3)–(5), Lemma 2](overlap_fields_all_dimensions_dec25.md)
  **62a24320746e84e9a011578754baed6f9886bbbd**.
* [Detector (4) and §3](overlap_curvature_gauge_dec27.md)
  **69042975e1d9bbeacd82ed3324b76ff3aa3908df**.
* [Test (1)–(5)](overlap_variation_test_dec27.md)
  **bbac3c67c66feaaab80ab5bd755b87d49e6ec1c9**.
* [Calibration (1)–(7)](overlap_variation_calibration_dec27.md)
  **360329061f0690f8a7c174d59eeab8ac0d6a1a01**.
* [Deletion (1)–(2)](overlap_variation_deletion_dec27.md)
  **9d55ce21d0122ce06d91e4024b8cc3c24b1a2f38**.
* [Zero (1)–(6)](overlap_variation_zero_dec27.md)
  **c9fda7d43d537854df5cdb593d15ebebfc653c5a**.
* [Spin (1)–(9)](overlap_variation_spin_dec27.md)
  **be65098bb0d708f185babdffaf05aed11c0ffb77**.
* [Period (1)](overlap_variation_spin_volume_dec27.md)
  **d74a183219329118aa63866e0ec8a220aae32de9**.
* [Weak graph (1)–(5)](overlap_variation_graph_dec27.md)
  **ae47b6bfaefde288240025c3576c762f8f9ab318**.
* [Hits (1)–(8)](overlap_marginal_hits_dec27.md)
  **040b0ea1ceb9c61557941c00b36f3505e49a0d6d**.
* [Current (1)–(5)](overlap_marginal_current_dec27.md)
  **ded8854379930864d38f6ac3f2b21acf75ce1a54**.
* [Null (14)–(22)](overlap_schedule_null_operators_dec26.md)
  **bd745e458279910f444eaa5ad59139a968b680b9**.
* [Incidence (1)–(6)](overlap_variation_incidence_dec27.md)
  **02ede945f88b2757c5fedf9d1f0454448adda994**.
* [Transport (1)–(5)](overlap_microscopic_marks_transport_dec26.md)
  **286cb32a18c186b232083936c10b49cb99eee797**.
* [Action (2)–(6)](overlap_marginal_action_dec27.md)
  **66598fccb82da60918af05e0fa2f2da9ce6daeb5**.

Use the zero vacuum energy selection, reference units, channel,
complement and signed coefficients of Projection. Consider plus
output and write $P_\pm$ for the chirality projections. The proof
with both spin spaces exchanged applies to minus output with its
own coefficients. An opposite measurement uses only $P_-$ centered
auxiliary letters. Allow arbitrary bounded Borel coefficients on
the shared gauge history and stabilized graph, including the empty
measured word. The variation norm below is that of the resulting
coefficient measures, including the finite exterior norm at the
fixed observation level $s$ and period $d$.

## 1. Suppression of one entire primary

Let $M=M_{0,N}=a_0/a_N$. Take any fixed list $I$ of fields of
dimensions $3,7/2,4$ in Measurements, with the prescription there.
For any row coefficient $b_N$ obeying
$|b_N|\le C_{\epsilon,d} M^{1/2+\epsilon}$ for every
$\epsilon>0$, the opposite measurement satisfies
$$
 \boxed{\displaystyle
 \big\|b_N\,\mathcal I_N(\mathcal E_1,T_N(O_I);\,\cdot\,)(h)\big\|_{\rm TV}
                       \le C_{s,d,I,h}M^{-1/3}.}                  \tag{1}
$$
Here $\mathcal E_1$ is the **whole** curvature times gluino
equation. Include every coincidence and the smooth joint tests
$h$ of Measurements. As there, take profile derivatives of lower
coordinates in their input tests. The proof uses neither a limit
of $b_N/M^{1/2}$ nor a Ward identity for the opposite measurement.

Use Measurements §§2–4 on this term alone. Its only birth is the
one-passive gluino deletion on the empty consumed set. In particular
the entire factor $T$ is present on its right before propagating
the new mark. The size (5) there holds by the hypothesis on $b_N$.
The variation error estimate there up to the last invocation of
Current is a linear estimate on the actual births and propagation,
so applies to this term. To prove (1) it suffices to show that
**all** its retained curvature and spin readings vanish.

Use the lift $\Gamma$ of inversion of all four axes and compose
it with the inverse charge rotation $\rho^{-1}$ of Charge on the
ordinary slots alone. Keep the passive covector in the dual action
of inversion, with no charge rotation. Thus at the constant readings
the characters are
$$
          F\ \mapsto F,\qquad
          X_\pm\ \mapsto -\mathrm i X_\pm,\qquad
          \zeta'_-\ \mapsto-\zeta'_- .
$$
Each ordinary covariant derivative changes sign. A physical
coordinate of weight $\Delta$ therefore has character
$\mathrm i^{2\Delta}$, also for a derivative retained in the
coordinate. To apply this count one needs equivariance of the
**combined** input on each sublist. For the ordinary products this
is Charge, Lemmas 1–4 and §4, and Reflection §5. The lift and the
ordered inverses intertwine these actions. Taylor terms transform
with all their derivative indices. In particular this argument
does not assign equivariance to an isolated band reading of
positive order. For the additional occurrence the passive column
has scalar spin action, and all matchings of ordinary slots still
have the neutral character by Charge, Lemma 1. The gauge operations
and unmarked state are unchanged. This proves the needed covariance
with $\zeta'$ present. A change of local lift uses the actual spin
transition. In each reading we use constant tests on the short lift,
with the full placements and children in that frame, as in
Measurements §5. No rotation of an individual gauge read is used.

At the initial deletion the coefficient has no ordinary letters.
Under the inversion with its dual action on the deleted slot, the
clover and $(1-D)C^{-1}$ intertwine the plus output. Hence the
initial character of this marked coefficient, **including** its
passive variable, is $+1$. On acquiring only weight-four labels
this stays $+1$. The possible reading $F\zeta'_-$ has character
$-1$. Consequently every $b_i$ of Curvature (6) vanishes, including
the readings of all forcings from proper subsets. Indeed the
constant tests used to form $b_i$ set every physical argument to
its assigned constant, on which inversion fixes the profile. With
the readings zero the signed recursion has no new subtraction.
This proves the assertion successively over the weight-four subsets.

On acquiring one weight-$7/2$ field and any number of weight-four
ones the character is $-\mathrm i$. The constant reading
$\zeta'_- X$ of Zero (1) has character $+\mathrm i$ for either
ordinary chirality. The constant ordinary band test respects the
charge by Charge, Lemma 2, or directly at zero momentum. Thus each
$m_{l,N}(J)$ of Measurements §4 vanishes as well, inductively in
the descending steps, including hits from the preceding class.
A test remainder, a hit containing a weight-three label, or a
second weight-$7/2$ label needs no character assertion. Their costs
are already included in Measurements (7)–(11). This proves (1),
with the graph restored by Weak graph as there.

## 2. A fixed test for single spin rows

There is a fixed observation level $t$ and one smooth local
profile $p$ for which the following matrix is invertible in the
successive limits. Its columns are the 24 measurements
$$
          Y_{\pi a}=\sum_y p(a_t y)
                 [F_\pi(y)\cdot X_a(y)]_{\rm guarded}
$$
at $t$ with one clover plane $\pi$ and one spin index $a$.
Use the actual masks and stencil normalization of the retained
raw basis of Fields, suppressing the common units. In particular
for any one plane the mask is independent of spin. Its rows are
24 physical singletons $P_{N,j}$ of weight $7/2$ on one profile
$p'$ separated from $p$. Use the same order in all entries,
$$
          A_{d,N}(j,\pi a)=\omega_{d,N}(P_{N,j}Y_{\pi a}).
                                                                    \tag{2}
$$
In (2) the spin label of $Y$ ranges over **both** chiralities.
We only apply the equation to inputs with $a$ in the minus space.
The plus columns in (2) can occur as outputs of a matrix acting
on those inputs.

For the all-physical matrix, start with a nonzero separation
in free theory. Its two-point matrix is nonsingular by the last
paragraph of the proof of Short, Theorem 3. Choose smooth
unit-mass profiles on small disjoint balls there. The singular
value stays positive by continuity of this kernel away from
zero. Short, Theorem 1, applied to the finite list of entries,
gives an invertible limiting physical matrix at a sufficiently
large **fixed** interior index $q$, in the coordinates of that
theorem. There are no lower odd fields at this weight. Thus its
two nonsingular basis changes are common to the respective
profiles, with no derivative terms. Fix $q$ and the resulting
physical profiles $p,p'$. In the reference coordinates write
$\gamma>0$ for the least singular value in the iterated limit.
Any reversal from putting the physical partner first is common
to all entries.

Apply Detector (4) with $\Delta=7/2$ to these two singletons,
distinguishing the one on $p$. To spell out why that proof
applies to this choice of first field, its inputs at the two
starts have the difference bound of Products (6) and their
reflections obey Reflection (13)–(14). Each cell in Detector
§3 has two odd labels, hence is even. Reordering the marked
labels in occupied cells for that estimate costs only the
source signs, and each singleton scalar vanishes by parity.
The one-label cost is at most $C M_{0,l}^{-1/2+1/40}$ and the
distinguished gain below $t$ is $M_{l,t-1}^{-1/20}$. Thus the
same weights, cross-group bound and mixed scalar restoration
of Detector §3 give error at most $C M_{0,t-1}^{-1/40}$ in
successive cutoff upper limit uniformly in large periods.
This use of the filled cells precedes the choice of $t$.
Choose it so the matrix error is less than $\gamma/4$ and the
whole finer displacement neighborhood of the measured slot is
strictly separated from the second support. The latter choice
uses the step displacement sum of Calibration §2, tending to
zero as $t$ increases.

By Fields (4)–(5) and Products (3) every retained first
singleton is a linear combination of the columns of (2).
There is one curvature and one letter and no differences.
The signed average in Fields preserves that span, including
the orientation-dependent masks. The matrix $B_{d,N,t}$ of
these coefficients is bounded at this fixed $t$, uniformly
in the two regulators, by Columns (8) and Products (6) as in
Test §4. Hence $A_{d,N}B_{d,N,t}$ has least singular value
at least $\gamma/2$ beyond successive thresholds, decreasing
the error allowance if needed. Limits (1), (8) give the two
limits $A_d,A_\infty$ of $A_{d,N}$. Applying the lower bound
to the adjoint product gives
$\|A_\infty^\dagger z\|\ge\gamma\|z\|/(2\sup\|B_{d,N,t}\|)$.
This proves the assertion without a limit of the retained
normalizations.

## 3. The secondary coefficients of the projected equation

For the remainder of this note let $I$ consist of the thirty
low fields, of weights $3,7/2$. Write $V$ for a null direction
in Projection §1 and use
$$
 \ell_N(V)=\frac{a_r^4\alpha_2(V)}{Z_N q_N},\qquad
 b_N(V)=a_r^4\left(\alpha_1(V)+\frac{\alpha_2(V)}{q_N}\right)
$$
with the period implicit. Use the difference of the **completed**
expressions in Projection §4, denoted here by $U_N(V;I)$.
Its primary is exactly (1) with the displayed $b_N(V)$.
The bounds there apply by Projection §2 and $q_N\to1$.

The only possible secondary acts at one weight-$7/2$ field
$O_i$ with relative order zero. For a fixed output component,
let $\alpha_N^\Delta(V;O_i)$ be the sixteen gluino coefficients
of this secondary row, including its sign in Incidence and the
subtraction with the **finite** $\ell_N(V)$ above, with $a_r^4$
outside. Use the ordering with the incident label immediately
after the row. In a longer word move that label to this place
by the ordered source permutation. Define
$$
 g_N(V;O_i)=2a_r^4 h_N^{-2}C^{-1}\alpha_N^\Delta(V;O_i).
                                                                    \tag{3}
$$
The two spin indices on $\alpha^\Delta$ are the equation
index then the multiplier index. No derivative can remain
on a gluino equation at weight four. This is the cancellation
of the other twenty-four terms and the normalization of
Calibration §1 and Deletion (2). Independence from the
complement follows from the singleton coefficient extraction
in Null (19)–(20), as in Action §1. By Null (15), (21),
Projection (4) and Current (3) these matrices have bound
$C_{\epsilon,d}M^\epsilon$ for bounded inputs. Here and below
bounds on tensor maps follow by using fixed bases.

**Claim.** The matrices $P_- g_N(V;O_i)$ have limits in
bilinear map norm, first in the cutoff and then in the
selected periods. Denote the latter by $g^-_\infty(V;O_i)$.
On every opposite measurement the local limit of Projection
(6) **with its secondary terms** is
$$
 \boxed{\displaystyle
   \sum_{i:\Delta_i=7/2}\!\pm\,
      \nu_s\big(g^-_\infty(V;O_i); I\setminus\{i\}\big)(h_{\{i\}}).
       }                                                            \tag{4}
$$
Here $\nu_s$ is the ordinary spin action of Spin and Period,
and the signs restore the order specified for (3). The profile
uses the common diagonal of the two spin tests, with no extra
derivatives. The analogous formula holds in variation at
fixed period with its cutoff limits. In particular (4) is a
representation of the difference of Ward operations in
Projection (7) on these measurements.

**Proof.** Put $m_0=m_{d,N}(\varnothing)$ of Hits (1). Its
constant reading preserves the row chirality:
$$
             P_\tau m_0(g)=P_\tau m_0(P_\tau g)
                         \qquad(\tau=+,-).                         \tag{5}
$$
Indeed use a single matrix unit with row of sign $\sigma$
and column of sign $\chi$. In the correction $DgX$ for an
output slot of sign $\tau$, the ordinary charge is $\chi$
modulo four, so only an active letter of sign $\chi$ can occur
in the constant spin reading. Under inversion the kernel
$D_{\tau\sigma}$ acquires sign $\tau\sigma$, the passive
covector $\tau$ and the active letter $\chi$. The input
character is $\sigma\chi$. The constant output character
would be $\tau\chi$. All signed splittings in Hits (2)
commute with these actions as in §1. This proves (5) for
the correction, and the identity summand already has (5).
In particular we have not commuted $D$ past an arbitrary
matrix at the microscopic level.

Use Deletion (2) and Hits (1) on the secondary terms with
their actual matrices (3). No weight-four field is present.
The measured columns preserve chirality before the site
replacement. With $\nu^{(N)}_{s,N}$ of Spin and
$G_N=m_0(P_-g_N)$, (1) and (5) give
$$
 \left\| U_N(V;I)
   -\sum_{i:\Delta_i=7/2}\!\pm\,
        \nu^{(N)}_{s,N}(G_N(V;O_i); I\setminus\{i\})(h_{\{i\}})
        \right\|_{\rm TV}\le C_{s,d,I,h} M^{-1/4}.                 \tag{6}
$$
Use $\epsilon=1/12$ on (3). The $M^{-1/3}$ error of Hits
can absorb this growth. Its separate $L_N^{-3/4}$ estimate
for $m_0-1$ cannot be used in the same way.

Take the list $O_i,P_{N,j}$ and read $Y_{\pi a}$ with
$a$ in the minus space. Give the equation and $O_i$ smooth
profiles equal to one in the local frames throughout the
finer neighborhood in §2, supported away from $p'$. The
secondary using $P_{N,j}$ has zero test and only $O_i$
contributes in (6). The ordinary spin replacement there
is exactly
$$
            \sum_{b=1}^4 A_{d,N}(j,\pi b)\,G_N(V;O_i)^a{}_b .
                                                                    \tag{7}
$$
This uses a single letter and a gauge factor, so the mask
and the gauge factor are unchanged. The product of the two
tests on every contributing path equals one. We take the
ordered coefficient with $O_i$ first and $P_{N,j}$ left
of the observation as in (2), (3). There is no intervening
source in this ordering. The even secondary passes the
remaining tagged factor with positive sign.

Now $U_N$ has both limits by Projection §4. At fixed large
$d$, (6)–(7) give convergence of the entire column indexed
by $j$. Apply $A_{d,N}^{-1}$ to this column, using its
boundedness and convergence by §2. The four entries with
plane $\pi$ converge and are precisely the required row
of $G_N$ up to an error tending to zero. The second limit
uses $A_d^{-1}\to A_\infty^{-1}$. One plane suffices.
At each fixed $d$, Hits (1) gives $m_0\to1$ in operator
norm. It is invertible for large $N$ with inverse tending
to the identity. Thus $P_- g_N=m_0^{-1}G_N$ has the same
two limits. This is a recovery of (3) **with** $h_N^{-2}$.
It is independent of the successful detector by uniqueness
of the limits of these very matrices.

Finally apply Spin (3), (9) and Period (1) on the fixed
matrix units in (6). This gives (4), including joint tests
by their diagonal restriction and the smooth expansions of
Hits §1. The proof gives no limit of the complementary rows
$P_+g_N$, no lower bound for $b_N(V)$ and no assertion that
(4) is nonzero. In particular (1) cannot by itself calibrate
a same-chirality clover replacement. No grade is assigned.

## 4. Reproducible finite checks

Run `python3 -I -B -W error check_overlap_opposite_dec27.py`.
The program tested 465 field characters, 112 input and reading
comparisons including allowed controls and 256 matrix entries
of which 64 passed the two character conditions. The rational
free two-point example at displacement $(3,4,0,0)$ gave a
nonsingular $24$ by $24$ matrix and all 24 one-row recoveries
after two dense changes of frame. These checks concern finite
identities. The interacting separation and convergence arguments
are those in §§1–3.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
