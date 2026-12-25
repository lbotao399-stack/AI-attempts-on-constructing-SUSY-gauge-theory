# A uniform neighborhood for the original mass, including mixed local insertions

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap B08.5 and D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 25 December 2026 UTC.
Use [scalar (1)–(5)](overlap_charged_scalar_dec25.md)
at **b99f8311c83b4b8f20e6883f013614c8e75c565d**,
[connected (1)–(3)](overlap_division_connected_dec24.md),
blob **410a60374454c009fc491f795d845805283f7f17**,
and [collision (1)–(11)](overlap_division_collision_dec24.md),
blob **ac6ed47efd644e24705294419e44df5f2dff848e**.
We give the radius for the actual local integration
without putting any nonlinear mass term into the
bare exponent.

## 1. Initial data

Use the centered description (1)–(3) of
[action](overlap_charged_action_dec25.md). Set
$m(o)=b_N u(a_N o)$ with the tangent in scalar
(3). For a constant $u$ this is the original
mass. For a periodic test $u$ use exactly the
multiplication profile of
[local mass (1)–(6)](local_mass_spurion_full_sources.md).
Its matrix is $m+\sqrt{1-m}D\sqrt{1-m}$,
and in action (1) the inverse square root acts
on the fine argument **after** applying $B_s^T$.
Action (2) is then summed with $m(o)$ inside.
In particular the field derivative at a site
is $\lambda(o)^T C[(1-D)\lambda](o)/2$ with
the external rescaling and pair contacts of
local mass (6) when converting centered readings.

Take arbitrary mass labels, even of square
zero for now. The input for a label with its
profile is exactly the even raw stencil with
reference vector $h^2 a_0^{-3} v$ in
[inverse (7)](overlap_division_inverse_dec24.md).
Indeed $a_N^4 C_{N,0} h^2 a_0^{-3} v=h^2 b_N v$.
This also holds for the real uniform profile
one on the whole box. Include if desired
the current and independent pair labels of
collision §1, with their degree-two preimages
of collision §2 **only among those labels**.
Their generating variables are separate.
No term of initial degree at least two
involving a mass label is used in the centered
exponent. Use the unmarked real parameters,
including all the original thresholds, even
for complex mass. There is no shift in the
trajectory in this proof.

## 2. Absolute estimates

Give the labels nonnegative shares $q_j$ of
total at most one. Use radii $r q_j L^{7s/10}$
on mass labels and $r q_j L^{2s/5}$ on the
others in connected (1). These are estimates
on the same coefficients. At any fixed
physical radius we shall simply drop the
powers of $L$. The test space with its six
regular link derivatives, support exponent
two and exceptional branches is exactly
[tests §§1–3](overlap_division_tests_dec24.md),
blob **91e6fc7d795a6984db065e1c4855a78dffcd575b**,
with the array costs of connected §1.
Write $|\cdot|_s$ for this sum of costs per
root. Use $\gamma=1/25$ as in collision.

Let $J_s^m$ consist of the single mass terms
in the arrays after scalar extraction.
For each mass label the exact array map at
the root is
$$
   a_s^4 D_s^o C_{s,0} h^2 a_0^{-3}v,\qquad
                |J_s^m|_s\le C_m r L^{-29s/100}.                   \tag{1}
$$
The first formula acts on the one profile
through tests (4). The inequality follows
from tests (5), inverse (7) and
$4-3-1/100-7/10=29/100$. There is no scalar
at this degree. Write $G_s$ for the part
with only the other marks and no constant
term. By collision (11),
$|G_s|_s\le K r L^{-\gamma s}$.
All remaining terms containing a mass label,
in the regular and exceptional increments,
are denoted by $Y_s$. They start at $Y_N=0$
and have degree at least two.

At a step from $s+1$ to $s$, the radius
decrease on every term of $Y_{s+1}$ gives
at least $L^{-7/10-2/5}=L^{-11/10}$ as
a gain. Use the larger even linear constant
in connected (2). If the total nonscalar
increment at $s+1$ is bounded by
$K' r L^{-\gamma(s+1)}$, then, including the
extracted scalar $W_s^m$ containing any mass
label from this step, we obtain
$$
 \begin{aligned}
 |Y_s|_s+|W_s^m|_s
   &\le C L^{-1/10}|Y_{s+1}|_{s+1}
         +P (K')^2 r^2 L^{-7s/100},\\
 |Y_s|_s+|W_s^m|_s&\le K'_{2}r^2 L^{-\gamma s}.                     \tag{2}
 \end{aligned}
$$
The scalar norm uses its full recorded
support. In the first line we enlarged the
nonlinear cost to that of all labels, using
$p_s\le P L^{s/100}$ of collision (2) and
$2\gamma-1/100=7/100$. The maps use the
linear sum over the $L^4$ children already
included in connected (2). Choose $L$ large
enough that $C L^{-1/10-\gamma}\le1/2$.
Then take $K'>K+C_m$, $K'_2\ge 2P(K')^2$
and $r>0$ small enough that
$$
  r K'_2\le K'-K-C_m,\qquad
  P K' r L^{-\gamma}\le1/2,\qquad
                      r\sup_N b_N\le1/2 .
$$
The last supremum includes the periods and
is finite by inverse (7). This proves the
second line by induction. It also verifies
the smallness hypothesis at every step.
Enlarge the finite list of output exponents
before $L$ if needed. The constants and $r$
are independent of the number of labels,
cutoff and period.

The local analytic series now follows for
ordinary mass variables. For example assign
$k$ distinct copies out of $l$ copies of
one variable, each weighted by $1/l$.
On each $k$-subset the coefficient is the
same $k$th derivative with the indicated
powers of $1/l$. Their sum tends to that
derivative divided by $k!$, since
$\binom{l}{k}l^{-k}\to1/k!$.
The local formulas are symmetric on the
copies by polarization of each ordered
product, symmetrizing placements with the
same anchor estimates if necessary.
At half the radii the tail from degree $k$
is bounded by $2^{-k}$ times the full sum.
This proves passage to arbitrary finite
ordinary lists as in
[spectators §2](overlap_division_spectators_dec25.md).
It also proves the identities with the
microscopic mass: at each finite cutoff
all Taylor coefficients agree by the exact
word integration, and the converging series
give equality on the indicated disks.
## 3. Which scalars cancel

For compact profiles in a common physical box
$B$ take the exact scalar convention of
[scalar subtractions §§1–4](overlap_division_scalar_dec24.md),
blob **ada8435b94c8e452577f8dfbb943ba1707e3d01c**.
At fixed physical radii $r q_j/8$ subtract
the total Taylor jet through degree three
on the full diagonal whenever the lifted
support fits there. At degree one only the
independent bilinear can require a scalar
subtraction. For $W_s^m$ use (2), the same
four bounded physical derivatives and
$\rho_s=L^{-9s/10}$ of tests (1). At least
one argument has exponent $7/10$ and one
more has at least $2/5$. Thus the proof of
scalar subtractions (4)–(5) gives
$$
 \begin{aligned}
 \|W_s^m-(W_s^m)^{\rm loc}\|_{\rm phys}
     &\le C_B r^2 a_s^{-4}\rho_s^4
                      L^{-11s/10-\gamma s}
      \le C'_B r^2 L^{-37s/50}.
 \end{aligned}                                                       \tag{3}
$$
Explicitly the root count is bounded by
$C_B a_s^{-4}(1+n)^4$ at cover $n$, the
Taylor remainder by
$C(1+k)^4(1+n)^4\rho_s^4$ times the entry
norm at degree $k$. Sum $(1+n)^8e^{-2n}$
and use the reserved $2^{-k}$. The exponent
is $4-36/10-11/10-1/25=-37/50$. This proof
also applies to terms containing a constant
mass and at least one compact profile by
counting roots reaching that profile.
The unchanged profiles with no mass labels
keep their original subtractions.

For a **constant mass alone** retain the
exact sum of all its extracted scalar terms.
At a finite cutoff let $U_N(u)$ here denote
that sum over roots and steps, distinct from
the column $U_N^o$. It is holomorphic and even,
$U_N(0)=0$. It includes the constants extracted
from regular terms with their mask corrections
left in the arrays. In the physical vacuum
and in each measured numerator the same
factor $\exp U_N(u)$ occurs, hence cancels
identically on division. In particular there
is no need to assume that its second derivative
summed over the fine volume is bounded. No
mixed scalar depending on another mark may be
canceled in this manner. The mixed jet in (3)
is a local source counterterm and can be
restored exactly. For the original Ward
readings **restore it** if starting with the
subtracted presentation. Equivalently use
the finite original functional from the start.
All formulas for (1)–(3) act on centered
insertions. External dilations, mixed contacts
and ordinary noise are those of action (3)
and [chain §§1–2](overlap_occupied_chain_dec24.md).
In particular the uniform complex variation
of an individual dilation or inverse dilation
is bounded by $C b_N|u|$ on the disk above.
For a varying profile the same statement
holds with the supremum of the profile.

## 4. The normalized neighborhood and the local inverse

Use $u_0$ for the unmarked extensive constant
and $V_0=n_0(i)^4$ as in
[first boxes (1)](overlap_division_small_dec24.md).
At constant mass define
$$
  D(u)=e^{-u_0-U_N(u)}\mathcal Z(\beta_{\rm bare},b_N u).
$$
The variable $D(u)$ in this paragraph is the
compensated integral. The estimates above
give, for $|u|\le r/2$,
$$
       |D(u)|\le e^{M' V_0},\qquad
                     D(0)\ge e^{-w_0 V_0}.                         \tag{4}
$$
For the first bound take absolute sums in
the terminal exponential and in the disjoint
packing as in scalar subtractions (7). A
projected unit letter has operator norm at
most one. All new terms cost in total at
most $C V_0(K' r+K'_2 r^2)$ in the exponent.
Use first boxes (1) for the remaining absolute
estimate. The second inequality is exactly
[target (2)](overlap_division_target_dec24.md),
blob **6936a3f4221a396b3ca9ba879d862c113940fb99**,
with the common selection and onsets, and
its period-specific version elsewhere.
For $|u|\le r/4$ Cauchy's inequality gives
$|D(u)-D(0)|\le (4/r)e^{M' V_0}|u|$.
Consequently on
$$
 |u|\le \frac r8 e^{-(M'+w_0)V_0}
$$
the normalized denominator after extraction
has modulus at least $e^{-w_0V_0}/2$.
One may take $M',w_0$ nonnegative. This radius
is uniform in ultraviolet depth at fixed period
on the stated sequence. For the normalized
centered mixed functional with the compact
scalar subtractions, (3) contributes at most
$\exp(C_B r^2/(1-L^{-37/50}))$ in addition
to the bounds for the pure other labels and
the terminal estimate. This last mixed estimate
does not assert a period-independent normalized
radius or a bound on unrestricted unrenormalized
contact derivatives.

At every held output $s<N$ the line in
(4) of action is nonzero **throughout the
local disk**, prior to terminal division.
In the weak chart the same proof writes
it as the exponential of its unmarked
scalar plus the extracted and remaining
scalar increments to that level. At the
raw end $s=N$ the exponential in §1
still acts by the original $X$ operators.
Its separate line and logarithm are
computed in [bare §1](overlap_charged_bare_dec25.md).
The complete projected logarithm is the
retained graph plus all projected positive
degrees, now at this mass. Its estimates
(1)–(2) and action §3 are independent of
the vacuum volume price. In particular the
function
$$
                      f_N(u)=\mu_0(b_N u)/a_0
$$
is odd, analytic on $|u|\le r/2$ and bounded
there by a fixed $M_f$. Indeed take the
two-leg absolute sum per root and the two
normalized waves, exactly as in scalar §3.
The fixed factor $1/a_0$ is included in
$M_f$. Its derivative at zero lies in
$[3/4,5/4]$. On $|u|\le r/8$,
$$
 |f_N'(u)-f_N'(0)|
   \le \frac{2 M_f}r
      \sum_{\substack{k\ge3\\\mathrm{Taylor\ degrees}}}
             k(2|u|/r)^{k-1}
   \le \frac{32 M_f}{r}(2|u|/r)^2 .
$$
Choose a smaller positive radius independent
of $N,i$ making this at most $1/4$. On its
disk, integration of the derivative along
a segment gives
$$
 \boxed{\displaystyle
    \tfrac12 |u-u'|
     \le |f_N(u)-f_N(u')|\le\tfrac32 |u-u'| .}                       \tag{5}
$$
For the lower bound take the real part of
the difference quotient. Thus this actual
local mass reading is nondegenerate also
in limits of the analytic coefficients, by
compact convergence on smaller disks. One
can select those limits for all countably
many fixed periods together with the earlier
measure selections. No global identification
of all bare roots follows from a local inverse.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
