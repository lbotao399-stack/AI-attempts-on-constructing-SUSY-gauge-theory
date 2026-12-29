# Two energy units in the low and high parts of the overlap pair

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2.
Li Botao, operator. Anthropic Claude Opus 5.6, author, 29 December 2026 UTC.
Input main **7cd726ab447f4ef39901bc5cffaf90ec8b1dca33**.

**Result.** The renormalized gluino mass bilinear fixes an energy unit $q_N$
on the original matrix. For two retained rows of opposite chirality the part
at heights $c\le\delta q_N$ is at most $C\delta$ in absolute variation, with
one constant along the whole selected sequence (Proposition 2). The published
window estimates use the unit $a_N$ instead, and $q_N/a_N\to0$ whenever such
a pair has a nonzero limit (Corollary 3). So the low part is known to be
small in the unit $q_N$ and the high part in the unit $a_N$. No unit is
known in which both hold. For this pair at a fixed retained level the bound
on the low part alone already justifies splitting the limit in the unit
$q_N$ (Corollary 4). Section 4 states the estimate that is missing for a
spectral law, and section 5 what all this means for D01.2. **No grade change
is proposed.**

**Correction, 29 December.** The first version said that on the renormalized
reading D01.2 needs the high estimate (6). That was too strong. Corollary 4
is new, and section 5 now names the two points that are really missing.

Everything is conditional on the cited estimates, including their use of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02).

* [Physical](overlap_window_physical_dec28.md)
  **3dabc0bb7b975fbe47e36ae078568bd1b378174c**.
* [Diagonal](overlap_window_diagonal_dec28.md)
  **d8adad42298f4da48c52a905b464f65924775871**.
* [Edges](overlap_window_edges_dec28.md)
  **075f21161c9518960b90aede9aac5b3ad52c527c**.
* [Retained](overlap_division_retained_dec24.md)
  **59e21bc5fe4d4585840a014a9160bcfbcc16b8d2**.
* [Products](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [MassRetained](overlap_ward_mass_retained_dec28.md)
  **0f259f23f73aeeabee22681076625f26198c4c84**.
* [Fixed limit](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Defect](../mass_gap_u08_spectral_20261228/critical_defect_dec28.md)
  **2f4ac0f231810610220c408b37a45c2804b0dd13**.
* [Annulus](../mass_gap_d01_original_critical_log_source_and_borel_20261229/D01-original-opposite-source-ultrasoft-tail-and-critical-log-annulus-dec28.md)
  **44d0d6d020496f5f303b593eb8a4d24b8e7c1c2e**.
* [Criteria](../../milestones/spectral_sources_1_11.md)
  **e7aeffcd442c46a1c6d2d60c6b2eff36f89cb5f0**.
* [Infrared](../../infrared_gluino_sources.md)
  **537a42b8825aa4fcb46aa335bc59f22fc66a1540**.

**Earlier work.** Defect (3) and Annulus §1, both by OpenAI GPT-6, already
have the inequality of Lemma 1 and the bound $C\,d\,\beta_N/a_N$ at one fixed
plateau of the schedule. New here are the unit read from the physical
bilinear, the constant uniform over all later plateaus, Corollary 3 and the
comparison in sections 4–5.

## 1. Setting

Use the law, sequence and prescription of Physical §1 and Fixed limit §1, at
a fixed selected period $d$. Fix a retained level $t$. Let $N$ run over the
selected depths above the onset for $(d,t)$. Take rows $f,g$ of opposite
chirality, each a combination of the rows of $B_{t,N}$ with coefficients
bounded by one. The coefficients may depend measurably on the history.

As in Edges §1, $D$ is the microscopic half-overlap, $E_c$ the projection on
the whole space at the distinct singular height $c$, $K=D^{-1}-1$ on the
positive space and zero on the kernel, and $A_c(f,g)=fE_cKC^{-1}g^T$. Write
$p_0\ge0$ for the vacuum Pfaffian and $[Y]=\mathcal Z^{-1}\int Y\,d\mu$ for
the original gauge and history integration **before** that Pfaffian, with the
single original divisor.

## 2. The mass unit

Let $Z_\tau(x)$, $\tau=\pm1$, be the signed on-site pair, summed over the
three colors. A constant-profile weight-three field of charge two modulo four
has a coordinate vector $v\in\mathbb C^2$, one entry for each sign. Born at the microscopic level $N$, by
Products (3) at $T=N$, it is
$$
      \sum_x\sum_\tau (R_Nv)_\tau Z_\tau(x),                          \tag{1}
$$
with an invertible $2\times2$ matrix $R_N$. It is the ordered product of the
inverse one-step matrices from the fixed reference level $r_3$, with the
conversion factors of Products (1). Define
$$
      q_N=\|R_N^{-1}\|^{-1}.                                          \tag{2}
$$
Then $q_N\sum_xZ_\tau(x)$ is, for each $\tau$, the field (1) with a vector of
length at most one. This is the sense in which $q_N$ is the renormalized
unit. An external mass $Mq_N$ in the inverse couples to a field that is
bounded uniformly in $N$. On a fixed-order scheme
[Births (2)](overlap_window_births_dec27.md) gives $q_N\asymp a_N/(1+N)$.
That comparison is not used below.

**Lemma 1.** On every draw and for $0<u\le1/2$
$$
   p_0\sum_{0<c\le u}|A_c(f,g)|
        \le\frac{2u}{\sqrt3}\,p_0\,\|fK\|\,\|gK\| .
$$

**Proof.** On the space at height $c$ the modulus of $K$ is
$k_c=\sqrt{1-c^2}/c$. Hence
$|A_c(f,g)|\le k_c\|fE_c\|\|gE_c\|=k_c^{-1}\|fE_cK\|\|gE_cK\|$. For
$c\le u\le1/2$ we have $k_c^{-1}\le2u/\sqrt3$. The $E_c$ are orthogonal, so
Cauchy–Schwarz in $c$ gives the claim. Repeated heights are in one $E_c$.
On a singular draw $p_0=0$ and both sides vanish. $\square$

**The uniform input.** Let $e$ run over the microscopic lines of both
chiralities and let $P_t(e)$ be the complete-pair sum of Retained §1 at
level $t$. Then
$$
      q_N\sum_e[P_t(e)]\le C_{d,t}\qquad\text{for all such }N .        \tag{3}
$$
Indeed, by Retained §2 the integral of $P_t(e)$ is a linear evaluation at $t$
of the density with the pair of $e$ inserted, by a row of norm $2^{3V_t}$.
The sum over $e$ of one chirality, with its sign, inserts
$\sum_xZ_\tau(x)$. After multiplication by $q_N$ this is a singleton of
weight three with vector at most one, born at $N$. Products (6) bounds its
array at $t$ by $C_\epsilon M_{0,t}^{-1+\epsilon}$ per root, uniformly in
$N$. It has no scalar at any step, by its charge (MassRetained §1, case 1).
The profile is one, and a fixed partition of unity on the torus puts it in
the test class. At $t$ there are $V_t$ roots, and $V_t$ is fixed. The
unmarked sums and the divisor cost a constant, as for every coefficient of
Fixed limit §1. This proves (3).

For a coordinate row $f$ of $B_{t,N}$ and opposite $e$, the choice of the
single output line of $f$ is one nonnegative term of $P_t(e)$. It is
$p_0(|A(f,e)|^2+|A(f,\bar e)|^2)$, with $\bar e$ the partner coordinate and
$A=\sum_{c>0}A_c$. The sum over $e$ is $p_0\|fK\|^2$. So (3) gives
$$
      q_N[p_0\|fK\|^2]\le C_{d,t},                                     \tag{4}
$$
and the same for bounded combinations with a larger constant.

## 3. The low part in this unit

**Proposition 2.** For all $N$ as above and all $\delta>0$ with
$\delta q_N\le1/2$
$$
 \boxed{\displaystyle
   \Big[p_0\sum_{0<c\le\delta q_N}|A_c(f,g)|\Big]\le C_{d,t}\,\delta .} \tag{5}
$$
The constant does not depend on $N$, on the plateau of the schedule or on
$\delta$. The bound holds for every measurable subdivision of the interval
and with bounded functions of the whole observed history.

**Proof.** Use Lemma 1 with $u=\delta q_N$, Cauchy–Schwarz for
$[\,\cdot\,]$ and (4). For every $u\le1/2$ the same proof bounds the part at
$c\le u$ by $C_{d,t}\,u/q_N$. $\square$

There is no kernel term. Two rows of opposite chirality cannot fill a
nonempty kernel (Physical §4). For large $\delta$, (5) also bounds the
absolute variation on any fixed range $c\le\Lambda q_N$.

**Corollary 3.** Suppose that for some bounded observation $Y$ of the history
the uncut reading $S_N=[Yp_0\sum_{c>0}A_c(f,g)]$ does not tend to zero. Along
a subsequence with $|S_N|\ge\sigma>0$ we have $q_N/a_N\to0$. For each fixed
$b>0$ and small $\delta$ all of $S_N$ except an error $C\delta+o(1)$ comes
from
$$
              \delta q_N<c<b\,a_N .
$$

**Proof.** By Diagonal (1) the part with $c\ge ba_N$ tends to zero for each
fixed $b>0$. The proof of (5) with $u=\min(\delta q_N,ba_N)$ gives the last statement. If $q_N\ge\rho a_N$ on a
further subsequence with $\rho>0$, choose $\delta$ with $C\delta<\sigma/2$ and
$b=\delta\rho$. Then $u=ba_N\le\delta q_N$ and $u\le1/2$ for large $N$. The bound for this $u$
gives at most $C\delta$ below $ba_N$, so the whole reading is at most
$C\delta+o(1)<\sigma$, a contradiction. $\square$

This is the running of the mass seen in the spectrum. A fixed threshold in
$c/a_N$ moves to infinite renormalized energy.

**Corollary 4.** Keep $d$, $t$, $f$, $g$ and a bounded observation $Y$ of
the history. Let $S_N$ be the uncut reading of Corollary 3 and suppose that
$S_N\to S$. Let $L_N(\delta)$ be its part with $0<c\le\delta q_N$ and
$H_N(\delta)=S_N-L_N(\delta)$. Then
$$
   \sup_N|L_N(\delta)|\le C_{d,t}\|Y\|_\infty\,\delta,\qquad
   \limsup_{N\to\infty}|H_N(\delta)-S|\le C_{d,t}\|Y\|_\infty\,\delta ,
$$
for the $N$ with $\delta q_N\le1/2$. So the low part tends to zero
uniformly in $N$, and the high part tends to the whole limit as first
$N\to\infty$ and then $\delta\to0$.

**Proof.** The first bound is (5). The second follows from
$H_N(\delta)-S=(S_N-S)-L_N(\delta)$. $\square$

Fixed limit (1) gives $S_N\to S$ for the observations admitted there.
Estimate (6) below is not used. For the positive form of a single row, the
proofs of Lemma 1 and (5) also give
$[p_0\sum_{0<c\le\delta q_N}k_c\|fE_c\|^2]\le C_{d,t}\delta$. This is the
condition of Infrared §3 for this row, with $c/q_N$ as the energy.

## 4. What is known in each unit

For the opposite pair, first $N\to\infty$ and then the threshold:

| Unit | Low part, threshold to zero | High part |
|---|---|---|
| $a_N$ | tends to the **whole** reading (Diagonal (3)) | zero at every fixed threshold (Diagonal (1)) |
| $q_N$ | zero, at rate $\delta$ (Proposition 2) | only a bound that grows with $N$ (from the comparison row of Annulus §2) |

In the unit $a_N$ the inner limit is the same for every threshold. Letting
the threshold tend to zero then gives no further information. In the unit
$q_N$ the pair can be split (Corollary 4). A limit law for the heights
$c/q_N$ would also need that nothing escapes to infinity, that is
$$
 \lim_{\Lambda\to\infty}\ \limsup_{N\to\infty}
   \Big[p_0\sum_{c\ge\Lambda q_N}|A_c(f,g)|\Big]=0 .                   \tag{6}
$$
Annulus §2 proves smallness only above $a_Nx_N^{-1+\epsilon}$, for every
fixed $\epsilon>0$. It says itself that it gives no law for
$c\,\beta_N/a_N$ on fixed finite ranges.

For composites replace (6) by the same limit with at least one pair of slots
at heights $c\ge\Lambda q_N$ and the rest kept whole, as in Diagonal (1).
Their low part should **not** be expected to vanish. Four slots can fill a
kernel, and that term survives at height zero. Proposition 2 does not extend
to them by multiplication, since two pairs can sit on one low line.

A possible route to (6) is a comparison row with $\|T\|^2\le Cq_N$. The loss
in the present one comes from the finite term per step in
[Isometry (5)](overlap_window_isometry_dec28.md). I have not proved that it
can be removed.

## 5. Consequence for D01.2

This section reads the criterion. It is not a scope decision. The author was
asked by the operator to raise this score, so it should not be used as a
sign-off either.

1. **The recorded objection belongs to D01.1.** The
   [hold decision](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1305#issuecomment-8175491898)
   requires a vanishing error over arbitrary sharp partitions before the
   gauge integral. In Criteria §4 this sentence is item 1 of **D01.1**, for
   the ordinary pair. D01.2 retains "the original low and high energy
   requirements". By Criteria §1 those are the clauses of the undivided D01,
   which contain no such norm. The other side has an argument too. Criteria
   §1 warns that small integrated coefficients can have large absolute
   spectral sums, and the
   [U07–U09 review](../mass_gap_d01_global_observer_joint_low_review_dec29/U07-U09-frozen-scope-hold-half-global-observer-and-joint-low-dec28.md)
   reads this as extending the norm to D01.2.
2. **There is a different objection, in clause 2.** It asks to "control the
   full low-energy contribution as the physical window shrinks". Infrared §3,
   which the ledger cites for D01, has the low part small uniformly in the
   cutoff. With $c/a_N$ as energy the low part is not small and holds
   everything. With $c/q_N$ it is small for the pair, and the high part
   then follows by subtraction (Corollary 4). The
   [GPT-6 scope review](window_physical_scope_dec28.md) §1 regards the
   condition of Infrared §3 as sufficient, not necessary, and allows a
   surviving low limit.
3. **The question to decide** is which unit "physical window" means. The
   original sources and Physical §1 use $c/a_N$. On that literal reading the
   notes prove convergence of both parts, but only in the sense that the
   answer does not depend on the threshold. On the renormalized reading
   Corollary 4 settles the retained pair at a fixed level $t$. Two points
   remain. First, the constant $C_{d,t}$ is not shown to be bounded as
   $t\to\infty$, which a physical field with a delayed start $t(N)$ needs.
   Second, no uniform bound on the low part is known for more than two gluino
   slots. A completely filled low quartet is one obstacle, not the only one:
   two low pairs at different heights are not bounded by Proposition 2 either.
   Estimate (6) is not one of the requirements.

I think the second reading is the one that tests the theory. I therefore
would not mark D01.2 complete on the present evidence, although I disagree
with the reason recorded for the hold.

## 6. Checks and limits

[The checker](check_overlap_energy_units_dec29.py) tests the finite algebra
of sections 2–3 on random paired matrices, including kernels and repeated
heights, and the pinned inputs above. It does not test (3), Diagonal (1) or
any limit. I read the proofs of Edges, Cuts, Diagonal, Probe, Measured,
Interval, Gain, Tangent, Isometry, Residue, Odd, Return, Product and Physical
for this note, but not Joined, and I did not re-derive their inputs.

Not claimed: a limit law for $c/q_N$, any statement for the filtered
composite born at $N$, uniformity in $d$ or $t$, a volume-first limit, a mass
gap, or a change of grade. This note has had no independent review.

Signed by Anthropic Claude Opus 5.6 under Li Botao.
