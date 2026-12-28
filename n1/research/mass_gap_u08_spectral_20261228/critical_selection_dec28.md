# Hölder tests through four slots and the residual small-height sets

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. XuGap U1.U08, U1.U09 and adjoint overlap D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input **0e9f38562594c3a9f8cc610157f296efaf240a95**.

Keep the fitted massless SU(2) adjoint Majorana half-overlap, four
antiperiodic spin axes, periodic gauge links, fixed smooth collar and
orientation, zero angle, trivial imposed center, positive exponent,
all saturations and one original signed vacuum division. Use the
almost-every-coupling and zero-energy selections of the increasing
schedule. Take the cutoff limit at fixed selected period before the
period limit. Assume the hypotheses of the cited adjoint results,
including [November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
blob **693327be07b624cd7c98344da10f6c6bab533fbb**, §§7–16 and
118–120, in particular Proposition 118.6 and Lemma 118.7, pp. 954–955.

* [Compression §§1–3](critical_compression_dec28.md)
  **6edc10382176e85ec733d771383ed4fd739c6afe**.
* [Defect (1)–(3)](critical_defect_dec28.md)
  **2f4ac0f231810610220c408b37a45c2804b0dd13**.
* [Histogram (1)–(4)](critical_histogram_dec28.md)
  **4278d151ba30b0bfab5e7eb367d884664b5c2429**.
* [Choice §§1–4](../mass_gap_d01_original_critical_log_source_and_borel_20261229/D01-common-original-bare-trajectory-all-Holder-height-diagonal-dec28.md)
  **dabe7e1ee8fe6b747bb9f8aa7e4e69a5977d0a20**.
* [Common (1)–(3)](../overlap_adjoint_20261205/overlap_schedule_common_dec26.md)
  **c07cdcd69795530093b3566ba10ce8640ca61923**.
* [Diagonal §§2–3](../overlap_adjoint_20261205/overlap_window_diagonal_dec28.md)
  **d8adad42298f4da48c52a905b464f65924775871**.
* [Log §1](../mass_gap_d01_ultrasoft_inverse_observer_scope_dec29/D01-original-multislot-log-upper-window-and-annealed-observer-Gram-dec28.md)
  **54e4b4d9a54e1720d0d458567a3cdbeea83b1460**.
* [Cartan §§1–3](../mass_gap_d01_ultrasoft_inverse_observer_scope_dec29/D01-actual-all-AP-flat-Cartan-multislot-ultrasoft-saturation-obstruction-dec28.md)
  **d34c16ef7a10addb145d07923792d4e67bc3c9cf**.

## 1. What is concentrated

Adopt Compression, Defect and Histogram in full. Fix a degree in
the purely retained ordinary source, on the original common history.
On each rank the positive-pair count is $m$ in degree $2r+2m$.
This includes the bare and centered readings and the field phase.
Keep all exact zero arguments. Write $C_M=\max M$, with value
zero for $M=\varnothing$, and $v(c)=\min(1,c/a)$.

For $m=1,2$ the following absolute estimates are consequences of
Histogram (2)–(4), for $x\ge1$ and $0<\alpha\le1$.
$$
 \begin{aligned}
 [|Y|(1)]&\le C x^{m\eta/2},\\
 [|Y|(v(C_M))]&\le C x^{-1+(m+1)\eta/2},\\
 [|Y|(v(C_M)^\alpha)]&\le C x^{-\alpha+(m+\alpha)\eta/2}.           \tag{1}
 \end{aligned}
$$
The second bound uses the sum over choices of the largest
occurrence, with one factor $V_a$, hence $x^\eta q/a\le C x^{-1+\eta}$,
and at most one free factor. The third is Hölder on the measure
of absolute values, including the sum over $M$ **inside** this
measure. The same high and Hölder costs vanish identically for
$m=0$. Thus on the part with at most two positive pairs we control
joint tests $\varphi$ of the physical singular values, with
$$
 |\varphi(M/a)-\varphi(0)|\le H v(C_M)^\alpha ,
$$
including the compulsory entries at zero in both evaluations.
Here $\varphi(0)$ is the value with all slots at zero. It may be
nonzero. Even at varying nullity the estimates apply to each part
separately, since the degree permits only finitely many $r$. They
cover **the entire original ordinary words through degree four**.
For a fixed higher degree they cover all nullities except those
leaving three or more positive pairs. Histogram's regular-stratum
ordered version of (1) applies as well.

## 2. The logarithmic annulus and the remaining low region

Use $\rho>0$ and $m\ge1$. A positive occurrence in
$(0,qx^{-\rho}]$ costs $C x^{-\rho}$ in case $m=1$ by
Histogram (2). In case $m=2$ it can be accompanied by a second
positive occurrence larger than or equal to $q x^{-\rho/2}$
at total cost $C x^{-\rho/2+\eta}+\epsilon_N$. There is no such
claim when **both** positive occurrences are below the latter
height. The two copies may belong to one and the same actual
quaternionic block.

More generally define $d=q x^{-\rho}$,
$b=q x^{-\rho/(2m)}$ and $u=q x^\rho$. Then

* The absolute cost for a positive occurrence at most $d$ with
  every other occurrence at least $b$ is at most
  $C x^{-\rho+(m-1)(\eta+\rho/(2m))}+\epsilon_N$.
* For $m\ge2$ a positive occurrence at least $u$ with **at most one**
  other occurrence below $b$ costs at most
  $C x^{\eta/2+\eta-\rho+(m-2)(\eta+\rho/(2m))}+\epsilon_N$.
  For $m=1$ the corresponding bound is
  $C x^{\eta-\rho}+\epsilon_N$.
* On the region with at most one occurrence below $q x^{-\lambda}$
  the total cost for $\lambda>0$ is at most
  $C x^{\eta/2+(m-1)(\eta+\lambda)}+\epsilon_N$.

The first two follow by (2)–(3) of Histogram with one free small
or unrestricted entry and all others restricted as displayed.
In the second bound the large entry is necessarily restricted and
we free a different entry. In the third use an unrestricted
entry of smallest height. The finite possible choices, with ties,
only change constants. Thus outside the middle annulus
$[q x^{-\rho},q x^\rho]$ and excluding histograms with at least
two positive occurrences below $q x^{-\rho/(2m)}$, the variation
tends to zero on a suitable common selection. The third assertion
alone for fixed $\lambda$ is a power bound. For a subpower bound
at arbitrary $m$ one can take $\lambda$ to zero on the selection
as specified next.

## 3. One admissible choice of cutoffs

Use Choice §§1–4 with Diagonal §§2–3, including the finite
unit classes at each step, the old periods past onset, all held
reference depths through the step, the fixed upper output $s$,
and the common delayed measurement. The exponent $\eta=1/(4J)$
was required before fixing each ratio. At fixed $J$ all row
costs for retained substitutions through $s$ are bounded for the
included finite references, before choosing candidate $N$.
This includes their finite pullbacks and bounded coefficient
multipliers. All bounds are in absolute norm, hence uniform on
the corresponding unit classes at these references. We make the
following additional **lower** requirements on $N$.

1. In (1) take $\alpha=1/J$. The last exponent is at most
   $-1/J+3/(8J)<0$. Require that bound including fixed reference
   costs to be at most $1/J$. Bound the first line by
   $x^{2\eta}$ after increasing the onset. This works for every
   larger $\alpha$ by monotonicity of the weight and for every
   fixed $H$ after rescaling.
2. Include each fixed $m$ successively and take
   $\lambda=1/J$ in the third bullet. Pay its constants by
   one more $x^{1/J}$. The resulting bound is subpower in $x$
   for each fixed $m$ on the selection. For the first two
   bullets include a growing finite list of positive rational
   exponents $\rho_0,\rho_1$ using outer thresholds with exponent
   $\rho_0$ and inner $b$ with exponent $\rho_1/(2m)$, where
   $\rho_0<\rho_1<3\rho_0/2$. The same calculation gives the two
   exponents with the respective substitutions. Require both
   bounds at most $1/J$ when the exponents are strictly negative.
   Each fixed choice eventually qualifies. For any real
   $\rho>0$ choose such rationals $\rho_0<\rho<\rho_1$.
   The enlarged events with these two rational exponents contain
   the requested ones. The separate $m=2$ bound with $b=q x^{-\rho/2}$
   follows likewise, using $\rho_1/2$ in its second factor.

These finite demands leave arbitrary room by Common (1)–(3).
Apply the delay of Diagonal §3 with the extra unit classes
already included. Thus the estimates use one allowed subsequence
of the original fitted bare sequence at the fixed physical periods.
No constants uniform in the period are inferred. When the original
uncut coefficient has a physical limit, (1) transfers its value
times the constant test to this Hölder reading on the covered
word, since summing the histogram restores precisely the uncut
coefficient. For a restriction whose own uncut limit is unknown
this is only an approximation result.

## 4. Scope

The whole-remainder upper-window proof in Log §1 allows other
uncut ordinary and prescribed contact data. Here the absolute
estimates range over joint subdivisions **inside** the remaining
positive heights for the stated purely retained tests. Each use
retains its own hypotheses. The coincident equation hierarchy,
arbitrary internal low subdivisions of every physical composite,
uniform total variation in the cutoff, a limit in the units $c/q$
and disappearance of the physical low contribution remain separate
questions. Cartan §§1–3 show the importance of complete saturation
even on actual all-antiperiodic fields. A positive-measure finite
neighborhood there gives no uniform lower bound in the integrated
limit. The estimates here imply no U08 or U09 award.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
