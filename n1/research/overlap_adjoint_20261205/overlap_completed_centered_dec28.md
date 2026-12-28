# The contact of one continuing row with a specified centered letter

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E10.2, E07.2, E08.2 and E12.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input **a300d4d1f3d72b24d22c48792fa481c6216896be**.

Use the fitted massless SU(2) adjoint Majorana half-overlap, four
antiperiodic spin axes, periodic gauge links, fixed smooth collar and
orientation, zero angle, trivial imposed center, positive exponent,
all saturation strata and one original signed vacuum division. Keep
the increasing schedule, almost-every-coupling and zero-energy
selections and the cutoff limit at fixed selected period before the
period limit. Assume the cited adjoint estimates with their hypotheses,
including [November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
blob **693327be07b624cd7c98344da10f6c6bab533fbb**, §§7–16 and
118–120, in particular Proposition 118.6 and Lemma 118.7, pp. 954–955.

* [Action (2)](overlap_reconstruction_release_dec27.md)
  **11b7924b4e19107648f7b350fa9fd15cd46f6103**.
* [Rows (2)–(4)](overlap_breaking_multiple_release_dec28.md)
  **b6a87af824408c37ca3ca3f570dda2d7204a3a8f**.
* [Cuts (1)–(4)](overlap_breaking_multiple_cuts_dec28.md)
  **b2eac653458dbc85b3ea132cec2440ecf4d03118**.
* [Frames §§2–4](overlap_breaking_multiple_sites_dec28.md)
  **75387e15416917a6020e86a828ced895a453cea2**.
* [Transport (1)](overlap_breaking_rays_graph_dec28.md)
  **ff60536f019acea0e09020f47f0f534009ff0869**.
* [Raw §§1–2](overlap_breaking_multiple_contacts_dec28.md)
  **0fc03bbe0142dbaa54a6c0993bfe3b3cc686099c**.
* [Near (2)–(5),(8)](overlap_local_ward_incidence_dec28.md)
  **39dcf4cad175eddb0bda9a7dcb317680d38b5183**.
* [Local §2](overlap_joint_schedule_local_dec26.md)
  **b2fa9955f2a05b98345fa2e6112b989148dfae21**.
* [Pairs §3](overlap_local_pairs_dec28.md)
  **5ef2d39173643b9b93c1ed3a5336e2309d5cf2f3**.
* [Graph §§2,6](overlap_local_pair_graph_dec28.md)
  **d4a822ddc90f02618319e2c82b346e1d887d2099**.
* [Equation §3](overlap_local_equation_rows_dec28.md)
  **2ec96b8f9eaacf4e85450352b81b3383e5bb5265**.
* [Step (1)–(5)](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.

## 1. One actual site

Take a single microscopic row $U$ of Raw §1 with its site profile
$f$, in either chirality. This includes the two equations, their six
breaking parts with the allowed charge choices and masks of Action,
and the clover currents. When a test derivative occurs, take it on
the entire test as in Near (8) first and use this resulting profile
on the undifferentiated current. Use bounded smooth sets with the
original lifts. Take fixed selected period $d$, sufficiently large
fixed output level $t$, spacing $a=a_N$, ratios $m_s=a_0/a_s$,
$M=m_N$, $H_s=M/m_s$, $L_s=m_s/m_{s-1}$, and parameter
$y=x_N=x+(11/(3\pi^2))\log M$.

Use $\nu(U(f);v)$ of Rows with just one additional specified
centered coordinate at fine site $v$ in the prescribed order.
There is no direct shift or assigned output multiplication on
this coordinate. Keep the entire centered exterior output and
history $A$ at $t$, the measured graph $W$, polynomially many
straight intervals and individual links in $y$, and the fixed
number of monotone matrix entries of Transport. Use the original
exterior Hilbert norm in variation on the observed arguments, with
the same distinction as Transport between entries and Borel tests.

Fix the contact level $q$ of Near and use its very bump
$\eta_E((av-x)/a_q)$, with the original periodic copies and the
spin lift from $av$ on the chart. Uniformly in $v$, the paths
and frames in this domain, for every $\epsilon>0$,

$$
 \boxed{\displaystyle
 \sqrt a\,\big\|\nu(U(f);v)
     -\nu\big(U(f(av)\eta_E((av-\,\cdot\,)/a_q));v\big)\big\|_{\rm TV}
       \le C_{\epsilon,q,t,d} M^{-1/2+\epsilon}.}                  \tag{1}
$$

In particular the operator on the right of the subtraction keeps
the extra centered letter, its actual color transport, the whole
common gauge draw and the original $U$. It is precisely the
zeroth Taylor term in the root argument of the **near** part
of this incidence. The difference of the two profiles vanishes
at $av$. We prove the estimate before $\sqrt a$ for any profile
vanishing there. This also compares two fixed choices of near
level with the same central value. For a clover current the
unsubtracted bound in (1) holds by Raw §1 and Rows (4) with
$m_s^{-1/2}$ at every success and the bare $M^{-1/2}$ at a leaf.

## 2. Variation inside the set of descendants

Use the actual signed replacements at eligible sites of Rows §§2–3
with $r_0$ the first level with $m_{r_0}\ge T=\exp(y^{1/100})$.
All eligibility, first-clean and inspection decisions use the
original geometry and flags. Apply Transport §§2–4 and Frames
§§2–4 with this same geometry. Their errors and the truncation
errors of Rows are smaller than $C_p M^{-p}$ for every fixed
$p>0$. A success $(s,o)$ at level $s<N$
retains the full group of fine descendants there, summed with the
original signs. Only **after** the comparison split the pure
singleton $G_s(o)$ of Action (2). In particular every cut has
used the smooth test and no differentiated restriction.

Write $o_r$ for the level-$r$ ancestor along one descent,
so $o_s=o$ and $a_r o_r$ is its embedded physical site. Use one
lift on the whole subtree, which has diameter at most $C_d/m_s$.
The following telescoping sum on the original site row
is exact by linearity:

$$
 f(a_N o_N)=f(a_s o_s)+
     \sum_{\substack{s<r\le N\\\mathrm{levels}}}
                       (f(a_r o_r)-f(a_{r-1}o_{r-1})),\qquad
 |f(a_r o_r)-f(a_{r-1}o_{r-1})|\le C_d/m_{r-1}.                              \tag{2}
$$

The first term has cost $C_\epsilon M^\epsilon m_s^{1/2}|f(a_s o_s)|$.
Indeed use a fixed smooth cutoff equal to one on the subtree in
this spin chart, translated with its center. The translation
family is bounded in the original norms. Apply Action (2) to
**all** children of that site. For the term indexed by $r<N$
use the same argument at each descendant site of level $r$.
The coefficient multiplying this constant-profile singleton
is constant on all its fine descendants. Thus its cost there,
before the difference, is $C_\epsilon M^\epsilon m_r^{1/2}$.
It has odd parity. No scalar is extracted.

Continue each such single input from $r$ to $s$ with the
**total** anchor cost of Local §2. Pure one-label propagation is
linear, including the exceptional part. There is no second mark
in this propagation. Use two moments and six derivatives as in
Pairs §3, and the required extra cover reserve at the last step.
The interval bound is $C_\epsilon M^\epsilon(m_s/m_r)^{7/2}$
by the pre-ratio product in Pairs §3, exactly the interval
argument of Equation §3. This is after transport of a constant
group, so the regular and exceptional terms of that group enter
together. At $r=N$ start with the fixed-root first push of
Pairs §3 of cost $C_\epsilon M^{1/2+\epsilon}$. The missing
first ratio to power $7/2$ fits the loss by Step. These are
bounds on the **untruncated** success input. A root mask allowed
in Action stays on its whole original row.

There are $(m_r/m_s)^4$ descendants at level $r$. Thus the
cost of each level in the second term of (2), apart from the
arbitrarily small loss, is bounded by

$$
 C_d(m_r/m_s)^4(m_s/m_r)^{7/2}m_r^{1/2}/m_{r-1}
                      = C_d L_r m_s^{-1/2}.                      \tag{3}
$$

Sum over $r$ using Step and $N\le C(1+y)$. Choose the interval
losses before this sum. With the cover and slot weights required
in Rows §4 this gives
$C_\epsilon M^\epsilon(m_s^{1/2}|f(a_s o_s)|+m_s^{-1/2})$.
At $s=N$ the same upper bound holds at a failed or never
eligible leaf by the fixed-site cost in Rows §4, with no
telescope and the truncations there. No bound on the
derivative of an ancestor indicator has been used.

## 3. Distance to the remaining letter

Now let the profile vanish at $av$. Write $l$ for the
periodic physical distance from the above site of a success
or leaf to $av$, in units of $a_0$. Thus $|f(a_s o_s)|\le C_d l$,
by the chart estimate at small distance and the value bound
elsewhere. If $m_s l<T$, the bound from §2 is already at most
$C_\epsilon M^\epsilon(1+T)m_s^{-1/2}$. This includes $l=0$.

If $m_s l\ge T$, take $\sigma$ the first level at or above
$r_0$ with $m_\sigma l\ge T$. Then $\sigma\le s$ and
$m_\sigma l\le C_d T L_\sigma$. The odd block gains

$$
                          (m_\sigma/m_s)^{7/5}                    \tag{4}
$$

in the absolute integral with the original failure factor
$e^{-2\mathcal S}$ of Rows (4). We give the justification
since a fixed physical separation in Cuts by itself would
not suffice. At every level $r$ from $s$ down through
$\sigma$ the retained positions have distance at least
$c l m_r$ in site units. The bounded error of taking
ancestors and the polynomially large covers and short
displacements of Rows §3 and Cuts §3 fit inside half this
distance since $l m_r\ge T$. At a leaf the chain truncation
has polynomial radius as well. In the two positive readings
of Cuts §2 discard a connected meeting of this block with
the remaining site only through the arrival at $\sigma$.
At every possible extraction on this interval the spare cover
gives the same error as Cuts (3),

$$
              C y^C e^{-c T/b_N} e^{-2\mathcal S},
        \qquad b_N=\lceil(\log y)^2\rceil .
$$

The inspection labels are neutral. Keep their inflated radii
on both parts of the interval as in Cuts. The surviving odd
pair count in one complementary reading allows the radius
increase $L_r^{14/5}$ down to $\sigma$, with no increase or
deletion below $\sigma$. The bounded number of insertion-step
ratios fits a polynomial in $y$. The error pays every omitted
power of $M$. Cauchy–Schwarz on the two readings proves (4).
The projected reordering in Cuts §3 uses only the short
displacement margin here. A surviving adjoint already gains
$m_s^{-5/2+\epsilon}$, which suffices for (4), and the long
displacement estimate is unchanged. This argument permits
$\sigma=s$ with no increase. It applies after reassembly of
the windows as in Frames §4, without imposing any separation
from a link in $W$.

In particular

$$
 m_s^{1/2}l (m_\sigma/m_s)^{7/5}
      =m_s^{-1/2}(m_\sigma l)(m_\sigma/m_s)^{2/5}
      \le C_d T L_\sigma m_s^{-1/2}.                             \tag{5}
$$

For the second term of §2 one can discard (4). After restoring
failure factors the cost per tuple is at most
$C_\epsilon M^\epsilon m_s^{-1/2}e^{-2\mathcal S}$, absorbing
the subpowers in (3) and (5). The level choices, first eligible
counts and never eligible counts of Rows (2)–(4) cost at most
$C y^C(1+m_{r_0})^4$ after payment for all failed descendants.
This is within another arbitrarily small power. Summing and
restoring $\sqrt a$ proves (1).

The estimate localizes the possible unsuppressed centered
coefficient to the value on the diagonal. It does not bound
that value by a cutoff-independent constant or assert its
convergence. Direct shifts in Near (2) are separate terms.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
