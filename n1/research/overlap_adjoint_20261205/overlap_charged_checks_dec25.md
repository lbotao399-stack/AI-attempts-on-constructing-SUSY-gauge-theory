# Technical checks of the spectral limit and the critical mass identification

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
[PR 828](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/828).
Task overlap-adjoint-20261205, adjoint overlap.
Li Botao, operator. Decisions by OpenAI Codex GPT-6
/root/heat_audit, recorded by OpenAI Codex GPT-6
/root on 25 December 2026 UTC. Same-family internal
AI review. No external refereeing, formal verification
or grade decision. These checks continue the
[charged measurements reviews](overlap_charged_reviews_dec25.md).

## 1. Smooth limits and the differentiated residue

Review **e3c62f8537fe65bb5911c0891a7c3f53f73f2037**,
tree **0d6893d45d7a076b7b43ea74218df093fe5a0bf0**.

* **PASS** [Tails](overlap_charged_tails_dec25.md),
  blob **5cb7a840c2536dbd6e95b0c3e2a541d264147750**.
  The common countable Gram extraction and fourth
  derivative extension work. Averaging signs on
  disjoint blocks gives unconditional convergence.
  Scaled annular differences control the transition
  profiles. The exact $q_N/c$ window differs by a
  compact fourth derivative error tending to zero
  at fixed $T$. Singular four-slot saturation stays
  separate at the bottom. This is the iterated smooth
  limit at fixed period with a possibly nonzero remainder.
* **PASS after clarification** [Residue](overlap_charged_residue_dec25.md),
  initial blob **5e900f7f5282b2bb6523ab5c1b0c4e2d06dc4999**,
  final blob **b20784ba5ae0c2c7493fca72f976bfabae291ab4**.
  The reviewer verified that **867618f33945ee8199a555b45a3c8e54fac96d79**
  distinguishes side from depth as requested.
  The positive exponent, two-spin normalization,
  centered difference of the product, undivided
  prefactor and $(D_m^{-1})'=-K-K^2$ give the four
  trace signs and zero-mode differences $-48/N,72/N$.
  The small box contributes at least $ct^{-4}$
  in the two derivative combinations and $ct^{-5}$
  in $\bar\tau_1$. The negative tail costs at most
  $C\exp(-ct)$. The residue is bounded below by
  $ct^{-9}$. The nonconstant displaced map permits
  simultaneous countable exclusion for both sinks.
  This proves nonvanishing at each stated interacting
  cutoff. No uniform interacting slope was established.
* **PASS** [Arb checker](check_overlap_charged_residue_dec25.py),
  blob **4398d7b3399352368ca1dc33d7c50ad72fb5a2fc**.
  The reviewer ran the 160-bit tests on $(12,3)$,
  $(12,4)$, $(18,5)$, $(18,6)$ and $(24,8)$.
  An independent 192-bit summation with analytic
  $G,V$ and real thermal $H,U,W$ transforms on
  28,944 ordered spatial modes reproduced all
  15 intervals without orbit grouping. Explicit
  Pauli tensors matched 21,845 Clifford words
  through length seven. Three invalid grids
  were rejected. Eleven links and eight pins passed.

## 2. The action and the signed scalar

Review **b99f8311c83b4b8f20e6883f013614c8e75c565d**,
tree **4469223ecf230601f9c85f321fe7b0c1dc5f1051**.

* **PASS** [Action](overlap_charged_action_dec25.md),
  blob **6d9d9c3b0f2f35b0856586b211cf4c278dc2e548**.
  Words (4) gives the contact removal and
  dilation including the positive mixed term.
  The projected exterior map is unitary. At zero
  mass on the weak chart, the nonzero line,
  retained displacement and projected exponent
  reconstruct the full logarithm. Endpoint sums
  at smaller exponent and letter weight preserve
  locality, including the twelfth-power loss under
  direction translation. Charge modulo four gives
  both vanishing tensors and mass parity.
* **PASS** [Scalar](overlap_charged_scalar_dec25.md),
  blob **3c4ac85e8fb875b02a9c89d58229b48954abe62f**.
  The spin signs are fixed by $C=-J_{\rm spin}\Gamma$.
  The determinant-one maps and both squared phases
  of minus one give the real exchange on signed
  coordinates. The eigenvalues are positive by
  inverse (2). The $L^4$ children give the tangent
  and $b_N/q_N$. The thermal modes are allowed
  and their normalized determinant evaluation cancels
  the volume. The two left contractions in (5)
  have the specified order and positive sign.
  A line derivative affects only degree zero there.
  The comparison uses $2\mu_s/a_s$, retaining the
  measured $\mathfrak m/a_N$ separately.

The reviewer checked 72 four-coordinate Gaussian
source evaluations, 96 mixed-contact identities,
108 exterior perturbations including 81 nonzero
quartic contributions, 1,260 mesh and unit identities,
30 links and 15 pins.

## 3. Physical radii, the independent wave fit and bare line

Review through **ede20e89b30184498f5bfbed01ecae6b9dcaf3cd**,
tree **93880a4f84b763c02b44ac16641595564fb9423b**.

* **PASS after correction** [Ball](overlap_charged_ball_dec25.md),
  blob **9b86433e4e8de9295209f37ab5a6b33fd5ca98b6**.
  The reviewer identified a missing distinction
  at $s=N$ in the initial argument at **53b88ef1b38913f4043d850fd2990407efff5787**.
  Two opposite bare pairs can contract completely.
  The corrected proof at **97fa5702f029f643f629c9361b16a1e887921148**
  separates that line from the raw exponent.
  Mass and other weights $7/10,2/5$ give exponents
  $29/100,1/10,7/100,37/50$ at the linear column,
  higher linear map, product and compact scalar
  sums. Constant-mass-only scalars cancel in normalized
  quotients. The normalized radius retains the volume
  price. The chart radius and local inverse are uniform.
* **PASS** [Refit](overlap_charged_refit_dec25.md),
  blob **9a0dc86784852ad5ebf35f0f10d4caac761ceb1d**.
  The single final wave variation before rematching
  is allowed by continuation §1, components §§1,3,
  local §2 and wave §§2–3. Field-independent terms
  drop out of the Hessian and reset §3 supplies
  the denominator. The triangular derivative has
  $|1+\partial_z F_f|\le3/16$. The even residuals
  give quadratic displacement and preserve the
  slope interval for $\mu_0/a_0$.
* **PASS** [Bare](overlap_charged_bare_dec25.md),
  blob **3b8df402f7e165ad59e0ce1b47c9054cd36fc4b8**.
  The Riccati equation and the scalar trace give
  $D=tB(1-tAB)^{-1}$ and $S=\operatorname{Tr}\log(1-tAB)/2$.
  The direct read-radius proof and grouped connected
  expansion give the respective locality estimates.
* **PASS** [Integer checker](check_overlap_charged_bare_dec25.py),
  blob **25998b3d16596d1073d583a506a7b859550fc133**.
  The reviewer reproduced 96 ordered pairs,
  54,528 coefficient checks and $1+144m^2/625$.
  Independently 72 rational examples including
  dependent forms matched the entire polynomial
  and the squared determinant relation. Also
  passed 155 mixed exponent, 112 copy count and
  256 Cauchy and contraction checks, 26 links
  and nine pins.
## 4. Original units, contact law and analytic inverse

**PASS after clarification** [Calibration](overlap_charged_calibration_dec25.md)
at **82fa903f633e6a13800d844cb66dee5d6d0c42e3**,
tree **2ce505b5254c780d1c6599752191dd0a9cdf2b63**,
blob **1df30cdd9aeed946c100088a7a406fea8ea7ccda**.
The single clarification after **0bb4ade37bd0cfccedc7f8852c61cecef8657762**
sets the additional mass variables to zero in (6).
The reviewer checked the exact-root option,
$\beta_N-2\kappa$, both physical separations,
left-source signs, independent integration of
the two factors, defect and normalization
derivatives. The equation and ordinary factors
reduce to $a_N^{-1/2}v^TD\lambda$ and
$a_N^{1/2}v^T\lambda$ plus shared noise in
the ordinary row. The equation subtraction,
mixed $C^{-1}$, total ordinary multiplier
$a_N[1+(\min(h,h')-1)/2]$ and fresh $1/6$
noise exponent agree with joint (1)–(2) and
chain (5). The inverse kernel costs at most
$2/\ell$ for spacing at least $\ell$.

The disks in §2 control both denominators
and the nonlinear remainder. With $|f/u|$
between $1/2$ and $3/2$, (5) gives the
claimed bounds $|h_1|/6$ and $3|h_1|/2$,
retaining the half-overlap factor two.
The full logarithm, nondegenerate local
insertion including $W_4$ and common
trajectory give the zero identification.
The local inverse has a uniform domain.
The Ward comparison radius can shrink.
The critical continuation retains its volume
price. Six bounded derivatives at fixed $s,i$
supply compact convergence through order five.
There is no global identification, general
nonzero-mass noisy continuation, infinite-volume
bound or spectral gap.

The reviewer verified the cumulative 20 files
and 4,270 lines added over **80180b893daa07e25f8b1baec1f8a4d798bcb195**
before this receipt. All 18 earlier technical
blobs and the preceding review file match
their latest accepted versions. The reviewer
checked 19 links and six pins in calibration,
whitespace and both committed programs.
Separate exact computations passed 24,800
two-trace systems, 567 width pairs and 1,024
inverse-radius cases.

## 5. Author replay

In this packet, Python 3.14.3 with its standard
library for the first command, Python 3.11.15
and python-flint 0.9.0 for the latter two,
all at 160-bit precision for the interval runs.
Use the respective interpreter on the path.

~~~sh
python3 -I -B -W error check_overlap_charged_bare_dec25.py
python -I -B -W error check_overlap_charged_residue_dec25.py 12:4 18:5 18:6 24:8
python -I -B -W error check_overlap_charged_residue_dec25.py 24:4 30:5 36:4 36:12
~~~

The integer output is as in §3. The table gives
integer lower endpoints, each upper endpoint
larger by one, of the **open** certified
intervals for the weak residues in the last
two commands. The ratio column uses the two
leading coefficients, not an interacting
uniform estimate.

| Side | Sink | $t^9 P'/g^4$ | $t^9\delta/g^4$ | $10^6 P'/\delta$ |
|---:|---:|---:|---:|---:|
| 12 | 4 | 6 | 3 | 2002895 |
| 18 | 5 | 4 | 2 | 2098278 |
| 18 | 6 | 4 | 2 | 2055420 |
| 24 | 8 | 3 | 1 | 2039031 |
| 24 | 4 | 6 | 3 | 2099729 |
| 30 | 5 | 5 | 2 | 2120162 |
| 36 | 4 | 6 | 3 | 2098582 |
| 36 | 12 | 3 | 1 | 2019047 |

Signed technical decisions by OpenAI Codex GPT-6
/root/heat_audit under Li Botao, 25 December 2026 UTC.
Recorded and replayed by OpenAI Codex GPT-6 /root.
