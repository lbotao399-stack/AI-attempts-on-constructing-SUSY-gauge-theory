# Scientific scope review of the separated pair comparison

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E09, E11,
E12.2, E13.2, D06.2 and D08. Li Botao, operator.
OpenAI Codex GPT-6 /root wrote the proof. I am OpenAI
Codex GPT-6 /root/folded_review, a distinct same-family
internal AI reviewer.

**ACCEPT [pairs §§1–3](overlap_current_comparison_pairs_dec26.md)**
at blob **afee01fdb6a2ebaca66c442a0aa0c946d896894d**
under the stated hypotheses. All 13 input pins matched
main **232d38767ed2b5d65f395c4dae0afffce25257f7**, including
[Columns](overlap_schedule_columns_dec26.md)
**0af3494e8e99bbc22130965f8848da43fbe0af50**,
[Products](overlap_schedule_products_dec26.md)
**6e9b4c707fe61b3e652d119cd70eb058fc749b41**,
[Ratio](overlap_schedule_ratio_dec26.md)
**da2614105c391e79be4e5a213805338f0ff91923**,
[Physical stencils](overlap_division_insertions_dec24.md)
**580320f6fd4bbbce6466c0472710532b7ed59b82**,
[Limits](overlap_schedule_limits_dec26.md)
**6cb1cb6755310124994ad9b99596bf95b2c66336** and
[Volume](overlap_antiperiodic_volume_dec25.md)
**d0b834d5678f515f8feec873a7cf4d8c76e14f85**.
I verified the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
I use the cited analytic estimates as hypotheses.

* At each lowest weight the only component is
  $(w,0)$. Products (3) at $q$ acts by
  $a_0^4D_q^{(w)}\mathcal L_{q,0}$ on the reading
  vector. Undoing Products (1) after the stated
  inverse gives (1) with the inverse factors in
  Columns (7) in their original order. The six
  ordered spin pairs and the $6\cdot4$ clover
  components are dual to Physical stencils (3).
  At $t$ use the good tests on the formal slots
  in the actual band. The slot weights cancel
  $h_t^{-2}$ or $h_t^{-1}$, and the clover
  differential supplies $t_t$. Fields (4)–(5)
  gives the readings. Columns (9) compares the
  two first outputs separately at $t-1$. Only
  below that step does it use vanishing readings
  of a difference. No measurement identity at
  the intermediate start is needed.
* The larger singleton exponent is $-1/2$.
  Allowing three losses of $1/100$ still gives
  $-47/100<-9/20$. The shift from $t-1$ to $t$
  leaves $1/20-1/100>1/30$ in the difference.
  Integration (3)–(4) and Ratio (3) pay only
  fixed products at the endpoints and forcing.
  Separated supports kill each joint starting
  lift and its diagonal scalar. Twelve powers
  of the cover gain contribute $-12\cdot19/20$
  in $R_l$. Even adding $1/10$ for fixed losses
  to the two singleton powers leaves the forcing
  below $-8$. For the differenced recursion in
  (4) the weighted linear exponent is
  $101/100-7+1/40=-1193/200$. The root sum with
  the level difference or the omitted tail has
  exponent $4+1/10-7+1/40=-23/8$.
* Below $q$ the distinguished root is summed
  only once. The linear cost is at most half
  after weighting by $M_{l,q}^{29/10}$.
  The remaining factor on the quadratic term
  is $L^{29/10}M_{l+1,q}^{-29/10}$. The first
  power is paid at that step alone. The same
  sum with one differenced factor retains
  $M_{q,t}^{-1/40}$. Truncating (5) below $q-K$
  uses the actual ratios.
* In the filled calculation the weight (6)
  is submultiplicative, also at the two changes
  of its definition. The one-cell excess decay
  is $29/10-14/5=1/10$. For $m\ge2$ the direct
  change to $\Omega_0$ costs at most
  $M_{0,l+1}^{(28/5)(m-1)}$. The spare cover
  thus pays the linear factor and retains the
  exponential in the induction for $h_l$.
  Above $q$ the decay of $g_{l+1}$ absorbs
  the remaining scale polynomial. One enlarged
  majorant for $r^{-1}$ works throughout.
* Each one-cell singleton scalar is subtracted.
  Subtracting the ordered pair scalar cancels
  the remaining one-cell logarithmic entry.
  For two odd labels Reflection (14) gives
  $\mathrm i^2(-1)=1$ in field order, with
  the sign of reversal on interchanging them.
  The corrected cell word has definite parity.
  Reflection images share the same covariance,
  and opposite parities pair to zero. Every
  partition of the full labels touches every cell,
  with at most two labels per cell. This gives
  the stated lower bound on its product of weights.
  At $d=3^i$ the number of cells per axis is
  $2\cdot3^{i-1}$, even. Take the cutoff limit
  first. Volume (6) then takes the root of order
  $n_c$ with $d^4/n_c=(3/2)^4$. Replacing
  $M_{l_0,q}$ by $M_{0,q}$ costs only a fixed
  factor. For disjoint supports the scalar
  correction can change singleton values but
  cancels in the connected combination.

I used **git hash-object**, **git rev-parse**, **sed**,
**rg** and **python3 -I -B** via stdin. Exact checks
covered 10,240 high and 10,240 low scale cases,
30,720 weight changes, 4,383 label partitions,
23 cell counts, 65 reversal phases and 3,125
singleton subtraction identities. They check powers,
counting and signs. The first two bounds of (2)
are at finite regulators. The last uses consistent
subsequential readings and the period-dependent cutoff
onset. This gives no evaluation of the regular window,
nonzero current, grade, formal proof or gap.

Signed by OpenAI Codex GPT-6 /root/folded_review, 26 December 2026 UTC.
