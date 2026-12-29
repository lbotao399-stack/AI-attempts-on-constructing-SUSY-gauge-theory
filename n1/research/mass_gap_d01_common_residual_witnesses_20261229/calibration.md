# One prescribed trajectory and all the signed local masses

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
task overlap-adjoint-20261205, D01.2 and XuGap U03, U08–U09 and U12.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 29 December 2026 UTC.
[Input main](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/3440473a3b3fde16615456e17d7ae9a1840252b9).

## 1. Choice

Use the refitted trajectory of
[KineticTransport](../overlap_adjoint_20261205/KineticTransport/README.md)
(PR 1619) throughout this packet. We use its hypotheses
and those of [Start](../mass_gap_d01_vanishing_sea_mass_20261229/start.md)
(PR 1611), including the November inputs cited there.
This section specifies which of several finite-cutoff
experiments is used. It incorporates the
[distinct-family review of PR 1619](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1619#issuecomment-8189626760)
on B08.1–B08.4.

Take equal periods $d=3^i$ on its cofinal list.
Keep periodic compact $SU(2)$ links, trivial imposed
center background, four antiperiodic spin seams, one
adjoint Majorana, fixed positive exponent orientation,
the half overlap, smooth collar and all sectors at zero
angle. In the notation of
[Fit (1)–(5)](../overlap_adjoint_20261205/KineticTransport/fit.md)
write $l,n$ for the fixed ratio and depth, $L,N$
for the increasing prescription on its terminal plateau.
Then $a=a_0^1 l^{-n}=a_s L^{s-N}$ and $n-kN$ is
constant there, $L=l^k$. Put
$$
 u=\lceil N^\theta\rceil,\quad v=\lceil\sqrt u\rceil,\quad
 \rho=L^{-v},\qquad m=a\rho,\qquad D_m=D+m(1-D).                    \tag{1}
$$
Use the same $\theta$ as in Start and that plateau.
At every included period at this spacing take this
**same bare mass** in the action, the Pfaffian, the
vacuum and the corrected equations. Take the unique
small refit in Fit (2),(5). Thus $\lambda$ displaces
the auxiliary massless target to $x_*+\lambda$ and
$z$ is the change of the last original wave. Write
$\beta_{\rm bare}=\beta^1_n(\lambda)-2\kappa$. Use
[Division (1)](../overlap_adjoint_20261205/KineticTransport/division.md)
for the matching displacement in the increasing history.
The bare gauge coefficient is identical in the two
representations of this law. Each uses its actual draws
and conditional rows. Only the original kinetic reading
uses the additional last wave. In a reference comparison
a superscript $0$ without a stated displacement means
mass zero at $\lambda=z=0$. If we first compare with
zero mass **at** the displaced coupling, that intermediate
calculation has its own compensated vacuum.

## 2. The three readings

Use for B08.1, B08.2–B08.5, B09 and C16 the **one**
choice of the smooth function $\varphi$ of
[Weight §3](../overlap_adjoint_20261205/KineticTransport/weight.md),
fixed before varying the target. It is an existential
choice of the prescription in [Spin §5](../../milestones/overlap_spin_1_12.md).
Keep its rational $\rho_0$, the local test $\varphi$
and its scaled version $\varphi(\cdot/d)$, including
the separate admission and calibration tests of
[Calibration §§1–3](../overlap_adjoint_20261205/KineticTransport/calibration.md).
We make no assertion that the parabolic example has
the same value away from the reference zero. Use
[AP Ward (1)–(4)](../overlap_adjoint_20261205/overlap_antiperiodic_ward_dec25.md)
with all four differences and both spin contractions.
Thus $\delta=c_1\tau_2-c_2\tau_1$,
$P=s_2\tau_1-s_1\tau_2$, $\mathfrak m=P/\delta$.
The products use **two independent integrations**
and the square of the same normalization. The equivalent
defect formula retains its complete cubic term.
All normalized derivatives include vacuum differentiation.

Use the physical gauge Hessian at $2\pi e_0$ and
the projected wave at $\pm\pi(1,1,1,1)$ in Fit (1).
Their actual values and the price of the refit are
$$
 g(m)=x_*,\quad W^\chi(m)=0,\qquad
 |\beta_{\rm bare}(m)-\beta_{\rm bare}(0)|+
                |\lambda|+|z|\le C(1+n)^2\rho^2 .                  \tag{2}
$$
The running solution, domains and interval remainders
are those of Fit §2, including the full stationary
increments. The third reading uses the controlled
residual option of [B08 §3](../../milestones/B08_refinement_1_1.md),
B08.3 item 1 and B08.4 item 1. The exact fit at
zero mass defines the reference parameters. This
choice does not assert an exact positive-mass Ward zero.

## 3. The actual domain

Write $E_N$ for a bound $C_{\epsilon,d}\exp(C_{\epsilon,d}N^\epsilon)$
for **every** $\epsilon>0$ on the plateau, with
constants allowed to depend on it. Fixed products,
powers and depth polynomials can be absorbed.
In particular $E_N\rho$ tends to zero faster than
every inverse power of $N$ since $\epsilon<\theta/2$
is available. Put $U=m/b_n(\lambda)$ with
$b_n(\lambda)\asymp a/(1+n)$ by Fit (4) and
[Ward §1](../overlap_adjoint_20261205/KineticTransport/ward.md).
For real displacements used here, after removing the
unmarked and the pure mass scalar one can use the
fixed disk $|U|\le r e^{-(M'+C)V_0}/16$ of Ward §1,
with $r,M',C$ as there. It contains $|m|\le2a\rho$
at the chosen real displacement after delay.
For the joint physical determinant and vacuum use
the complex bidisk of [Tube (2)–(4)](../overlap_adjoint_20261205/KineticTransport/tube.md)
in $m/a$ and displacement. Its radius is $R/(16E_N^3)$
with $R$ there. The entire fitted segment
$0\le m/a\le\rho$ is in its interior quarter.
The derivative disks in bare parameters are Tube §3.
The dyadic denominators of the massless calibration
alone would not give this inclusion.

Use bars for $a^{-7}c_i$, $a^{-8}s_i$, $a^{-8}\tau_i$,
$a^{-15}\delta$ and $a^{-16}P$ respectively.
By Ward (1)–(2), at both distances,
$$
 |\bar\delta|^{-1}\le E_N,\qquad
 |\mathfrak m/a|+
 |\bar c_1|+|\bar s_2|+|\bar\tau_2|\le E_N m/a .                   \tag{3}
$$
Indeed the last three entries vanish at mass zero for
every real displacement by the AP identity, including
the noninvertible strata. The difference estimate
of Ward applies before any division. The determinant
can be kept within half its reference modulus as
in Ward §2. This retains half the absolute margin
of the corresponding reference calibration as well.
The fixed test is compact. The scaled test only uses
the fixed-period estimates and has its own onset.

## 4. The signed coefficient at every level

Use [Ball (1)–(5)](../overlap_adjoint_20261205/overlap_charged_ball_dec25.md)
and [Scalar (2), (4)](../overlap_adjoint_20261205/overlap_charged_scalar_dec25.md)
with the AP prescription on the real shifted unmarked
trajectory. The bounds are uniform in the displacement
used here by Ward §1. The signed physical coefficient
$\mu_j/a_j^1$ is read on the full projected logarithm of
[Action (4)](../overlap_adjoint_20261205/overlap_charged_action_dec25.md),
with its own scalar line divided out. At the bare end use
[Bare §1](../overlap_adjoint_20261205/overlap_charged_bare_dec25.md).
Both particle and hole tests are retained. For
$0\le j\le n$ first hold the real displacement fixed
and omit the extra last wave. By Scalar (4) and
[Log §§2–3](../overlap_adjoint_20261205/overlap_window_log_dec25.md)
$$
 \left|\frac{b_n(\lambda)}{a_j^1}\mu_j'(0)\right|
 \le C l^{-3j} c_{j,0}\le C'.
$$
Indeed $l^{3j}/c_{j,0}$ is comparable to $\beta_j/\beta_0$.
For degrees at least two, use only the mass variables in
Ball (2). Restoring **two** radii from $l^{7j/10}$
gives a factor $l^{-14j/10}$ in the bound at fixed
$U$. Thus the per-anchor remainder is at most
$C |U|^2 l^{-36j/25}$ by $14/10+1/25=36/25$.
The value projection of Action §3 costs a constant.
In the two-mode reading the root count cancels the two
normalized plane waves. Division by $a_j^1$ costs at most
$C l^j$. At the raw end the analytic bare test has
$O(|m|^2)$ remainder in lattice units. The last wave
is included by [Refit (4)](../overlap_adjoint_20261205/overlap_charged_refit_dec25.md)
on its actual branch. In particular
$$
 \frac{|U|}{2}\le|\mu_0/a_0^1|\le\frac32|U|,\qquad
 \sup_{0\le j\le n}|\mu_j/a_j^1|\le C |U|,\qquad
 |\mathfrak m/a|\le C E_N\,|\mu_0/a_0^1|/(1+n).                    \tag{4}
$$
The half-overlap mass in the defect convention is
$2\mu_j/a_j^1$. The last inequality uses (3) and
$b_n(\lambda)/a\asymp(1+n)^{-1}$. This includes
all induced higher-fermion effects and is a quantitative
identification of the two zeros on this tuning.
No uniform Ward inverse on a fixed interval is used.

## 5. The second representation

For the increasing history on the terminal plateau,
Division §3 gives $P_N\rho a_j$ per anchor at levels
$s$ to $N$, for a polynomial $P_N$. The projected
value tests lose at most another polynomial there.
Below $s$ use the finite prefix and place its constants
in the onsets at the given stage. The vanishing bound
in physical units also holds in this representation.
The estimates of [Selection §§1–3](../overlap_adjoint_20261205/KineticTransport/selection.md)
including the sharp estimates are on the real law
of (1)–(2). At any cutoff where the period factor
is needed impose $d E_N\rho\to0$ on the finite set
of included periods. The construction takes the
cutoff limit first, then the selected periods to infinity.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
