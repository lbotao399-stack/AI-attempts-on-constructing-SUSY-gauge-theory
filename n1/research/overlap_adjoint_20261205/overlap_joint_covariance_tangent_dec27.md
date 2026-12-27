# The exact logarithm in the external odd mass response from the singlet pair

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D11.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input main **b395e2c4c8bf5730de613af2549a4cb3ec85e109**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Assume the November estimates of §§7–16 and 118–120 used
in the common schedule, in particular Proposition 118.6
and Lemma 118.7 on pp. 954–955, and the cited adjoint
inputs. Use the massless SU(2) adjoint Majorana overlap,
periodic fundamental links, antiperiodic spin in all four
directions, zero angle with trivial imposed center, all
saturated terms and the original single vacuum denominator.
Take the cutoff limit at fixed period before the selected
period limit at the same physical scale.

* [Selection §§1–2, (1)–(3)](overlap_full_action_selection_dec26.md)
  **c47c278f5e4a4b6394f08b686e5bd419a4420732**.
* [Original trajectory §§1–4, (1)–(2)](overlap_antiperiodic_common_dec25.md)
  **7b906167516995dad0b39bbe0d74309ae5ea4eb4**.
* [Scalar §§1–3, (1)–(4)](overlap_charged_scalar_dec25.md)
  **3c4ac85e8fb875b02a9c89d58229b48954abe62f**.
* [Running Lemma 1, Theorem 1, (3), (14)–(22)](overlap_running_witness_dec25.md)
  **fc25eb5e0e1942bc56f8295f3e91f6762e24fed1**.
* [Inverse coupling (3)–(4)](overlap_occupied_running_dec24.md)
  **52565373e8e22a80c3396679b6485691534042a8**.
* [Interaction §§1–2, (1)–(2)](overlap_joint_covariance_interaction_dec27.md)
  **01bf2c4cddad5b79cf0fdea40aee47045217c994**.
* [External anchors (1)–(2)](../overlap_d11_nonexact_center_flux_20261226/anchors.md)
  **e686669dd2444546b08c5de651ab5e9fe3053b64**.
* [External sources (18)–(19)](../overlap_d11_nonexact_center_flux_20261226/sources.md)
  **dfe5aeeea49276fe93888dd2dfeebebd852e5d97**.
* [External mass §1, (M1)–(M3)](../overlap_d11_nonexact_center_flux_20261226/sheet/mass.md)
  **4ff5f016387e56d8fc013c7a48c00c13d5b21057**.

Use the external coefficients of
[Issue 907](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/907),
operator Renko6626, OpenAI Codex.
We sharpen the power test after (M2)
on the same physical selection as
Interaction. The constants and the
large reference threshold of Running
are assumed. No external coupling is
fitted.

## 1. The coefficient on the actual fitted cubes

Let $N$ be the original depth, $d$ the
physical side, $a=a_0L^{-N}$ the
spacing and $\beta_0=x_*$ the chosen
inverse coupling at length $a_0$.
The bare gauge parameter is
$\beta_N-2\kappa$ with the prescribed
collar shift. As in Scalar (3) use
the bare mass tangent $b_N$ for the
input $u$ in physical units. All the
numbers at a finite cutoff here can
depend on $d$. The two signed mass
components have a common scalar
direction. Its eigenvalue in the
one-step matrix $M_j$ of Running
Lemma 1 is $L^{-3}\lambda_j$.
The inverse product of Scalar (1)
has eigenvalue $c_{N,0}$ on that
line. The two conventions agree by
Running §1, including the letter
weight in the reading.

Write $K_q$ for Running §6 at level
$q$ of this same history, before
taking any limits. Then
$$
 \begin{aligned}
 K_q&=\frac{\beta_0}{\beta_q}
       \prod_{\substack{0\le j<q\\\mathrm{levels}}}\lambda_j ,
       \qquad
 c_{N,0}=
       \prod_{\substack{0\le j<N\\\mathrm{levels}}}
                            \frac{L^3}{\lambda_j},\\
 b_N&=a_0L^{-4N}c_{N,0}
       =\frac{a\beta_0}{\beta_N K_N}.
 \end{aligned}                                                       \tag{1}
$$
In particular $\beta_N$ in the last
formula is the step coefficient prior
to the shift. The symmetries and
average needed for the four antiperiodic
axes are those of Original trajectory
§3 and Running §2, including the
sixteen-mode test. Formula (1) uses
the signed tangent, not the norm of
an arbitrary inverse matrix.

For $q\le N$ Running (3) gives
$$
     |\log K_N-\log K_q|
       \le C\left(\frac1{n_0 L^q}+
                  \frac{\log x_q}{S_{x_q}}\right),                 \tag{2}
$$
where $n_0=1/a_0$, $x_q=x+q\ell$
and $S_y=\exp((\log\log y)^2)$ as
there. We have used $d\ge1$ and
the actual side at level $q$. In
particular $K_N$ is bounded above
and away from zero uniformly by
$q=0$. At fixed $q$ take the cutoff
limits for each retained period of
Selection and then their period
limit. These are the finite-coordinate
limits of Running §6. One can include
them in the original countable
selection since all later steps use
further subsequences. For any two
sufficiently large depths at fixed
$d$, the difference of their logarithms
at their respective last levels is
bounded by twice (2) plus the
difference of the log coordinates at
$q$. Let the depths increase before
increasing $q$. This proves convergence
at the last level at fixed $d$. The
same comparison then gives its period
limit $\log K_\infty$ of Running §6.
There is no need to exchange a volume
and a depth limit.

By Inverse coupling (4) with Running
§2, $\beta_N/\log(1/a)\to3/\pi^2$
in these limits. The positive constant
$\mathfrak b$ in the mixed mass
entry of Interaction (2) is exactly
$a_0^6\beta_0^2/(3h^4K_\infty^2)$
by Running (22), with $h$ the fixed
letter weight. Thus
$$
  \boxed{\displaystyle
    \lim_{d\to\infty}\lim_{N\to\infty}
       \frac{\log(1/a)}a\, b_N
     =\frac{\pi^2\beta_0}{3K_\infty}
     =\frac{\pi^2h^2}{\sqrt3\,a_0^3}
                         \sqrt{\mathfrak b}>0.}                     \tag{3}
$$
In (3) the pair amplitude is taken
on the zero-background law. No
amplitude in an odd background was
used to determine the conversion.

## 2. A necessary and sufficient test on each odd label

Let $B$ have odd Pontryagin-square
parity as specified in External anchors.
Use the notation of External mass,
$$
       X_B=\frac{[m]Z_{B,m}}{Z_{0,0}},\qquad
       R_B=\frac{Z_{B,m}}{Z_{0,m}} .
$$
Both entries of $X_B$ are positive
for fine enough meshes at the actual
coupling. $Z_{B,0}=0$ for every such
coupling. Differentiation of the ratio
along the input $u$ in External mass
(M1) therefore gives
$$
   R'_{B,u}=b_N X_B,\qquad
   \frac{R'_{B,u}}{aX_B/\log(1/a)}
      =\frac{\beta_0\log(1/a)}{\beta_N K_N}.                         \tag{4}
$$
The derivative of the denominator
is multiplied by zero and the gauge
derivative of the numerator vanishes.
The same scalar factor multiplies
**all** 28 responses. Thus at any
fixed retained side, and then for
the ordered limits, a finite positive
limit of $R'_{B,u}$ is equivalent to
one of $aX_B/\log(1/a)$. The two
limits are related by (3) after both
passages, and by the corresponding
fixed-period constant at the first
passage. The equivalences for zero
or positive infinity also hold.
For instance, a bounded $aX_B$ at
fixed $d$ forces a zero first response
in this coordinate, although this
growth can pass the necessary exponent
test after (M2).

These statements also distinguish a
total tangent from its compact reading.
In (M3) with velocity $b_N$ divide
the profile reading by
$a X_B/(d^4\log(1/a))$.
One gets exactly the right hand side
of (4) times
$$
              a^4
     \sum_{\substack{x\ \mathrm{in\ the\ cube}\\\mathrm{sites}}}
                           \varphi(ax) .
$$
Hence the ordered limit of this
quotient is (3) times the physical
integral of the prescribed compact
smooth profile $\varphi$. In
particular for a nonnegative profile
with positive integral the test for
a finite positive compact tangent
is convergence to a finite positive
number of $a X_B/(d^4\log(1/a))$.
This uses the original saturated
pair of External sources (18) on
the entire integral. It makes no
claim that a position-dependent
kinetic fit has been performed.

For the signed output coordinate
$2F$ of (M1) there is in addition
the factor $1/(2F'(0))$ between
$2/5$ and $2/3$ by Original trajectory
§3. One can select limits of those
derivatives as well by compactness.
For the measured Ward mass the factor
is instead the one in (M1), without
a uniform derivative bound here.
Neither (3) nor (4) proves the
required asymptotic size of $X_B$
itself. In particular a pressure
estimate per lattice site does not
evaluate the external response.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
