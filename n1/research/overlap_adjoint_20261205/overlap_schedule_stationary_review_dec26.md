# Scientific scope review of stationary estimates on the schedule

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D03.2.2, D04.2,
D07.2 and D10.2. Li Botao, operator. OpenAI Codex GPT-6 /root
wrote the proof. I am OpenAI Codex GPT-6 /root/folded_review,
a distinct same-family internal AI reviewer.

**ACCEPT [stationary schedule §§1–5](overlap_schedule_stationary_dec26.md)**
at blob **2aed01970a66f66d323d33ed362d1e66aabe5280**, subject to the
stated stationary inputs and side conditions. All eight local pins
matched at **63282bc15b9995d34570fc16e626196f0934f03a**, including
[spin history](overlap_schedule_bands_dec26.md)
**74bd292239c35addb62e0774ca61a0914f78a452**.
The inherited inputs matched main
**f921a940c3442c5042eb2b6dbcf6a66bef1e00b7**, including
[fixed kernels](overlap_order_kernels_dec26.md)
**2defd13a61842e148cf526e84dd05a93ce149c19**,
[stationary equations](overlap_occupied_stationary_dec24.md)
**be6db9289afcec35ad04616a858153b785a437dd** and
[gauge running](overlap_occupied_running_dec24.md)
**52565373e8e22a80c3396679b6485691534042a8**.
The [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
has PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

* November Definition 3.1 uses the incoming index. Sections
  9.5.3, 16.1 and 48 admit both transitions ending at an
  index. Choose the common gauge widths before the ratios.
  In (9.4) the inherited coefficient is at most $1/4$.
  The period correction of Lemma 9.3 stays separate from
  the kinetic coefficient. The loop radius can recover on a
  plateau since the loop does not enter the classical Hessian.
* In curvature order $k=1,2$ the inherited factor is
  $L^{5/2-3/2-2k}$. The old contribution to the exponent
  is at most $3a'd/L\le ad/2$, also after reversing the
  anchor. For the scalar with ordinary moment zero use
  $d/L\le L^{-1/2}$ up to $\sqrt L$ and
  $(1+d/L)/(1+d)\le L^{-1}+L^{-1/2}$ above it.
  The unit kinetic row has moment $1/2$, so the projection
  subtracts $2m$. Winding inputs keep $aLn_s/2$ in the
  exponent. The side threshold can depend on $a$.
* At each order the generated term depends only on earlier
  graph orders and the prescribed data. Once the earlier
  orders have recovered at both ends, doubling a small
  rate preserves (3) and the radius after $r$ steps is at
  most $4^{-r}B_{\rm in}+B_k(j)/3$. Apply this first to the
  linear graph, then the quadratic graph, then the scalar.
  Later rows need only finite radii at positive rates during
  each finite recovery. This also works in the weaker norms
  of (4). A truncated top plateau starts at zero. The next
  full plateau supplies at least $r(j)+1$ internal steps.
  After fixing these bounds the short displacement terms
  are small with the repair cap and the tail is small by
  reducing the rate.
* Strip the shortest sign on open paths. A disagreement
  consumes at least half the side, and a closed disagreement
  a whole side. On short lifts the fixed-tree inverse
  comparison uses the resolvent identity. Under the delay
  $C'_j,1/c'_j\le n_s^{1/200}$, the local exponent is at
  least $n_s^{199/200}$ and the incoming exponent at least
  $3^{3/4}n_s^{3/4}$. This gives (4)'s induction. The side
  threshold $b_i^2$ propagates by $b_{s+1}^2\le3 b_s^2$.
* The principal gauge factor is $L^4 L^{-2}L^{-2}=1$.
  The simultaneous gauge tangent kills the mixed response
  of the changed background at quadratic momentum order.
  Use November (122.6) and the single-step identity preceding
  (122.7) with cuts $M_{s,t}d$ before the limit in $d$.
  For matter, spin history (2) matches the actual neighboring
  projections. The residual mesh sum is bounded by
  $n_i^{-1/2}/(1-3^{-1/2})$. The two endpoint coefficients
  in units of $\pi^{-2}$ are $-11/3$ and $2/3$.
  Thus the center slope is $3/\pi^2$, with lower margin
  $9/11-3/4=3/44$ before the endpoint errors.

I used `git hash-object`, `git rev-parse`, `sed -n`, `rg -n` and
`python3 -I -B` via stdin. Exact auxiliary tests passed for 3,936
rate and radius recurrences, 3,240 scalar distances, 192 exponent
inequalities and 3,591 interval sums with varying block ratios
and test endpoint values. These supplement the estimates.
This covers stationary data with stage-dependent bounds.
It gives no common positive strip at unbounded order,
reentry of the integrated corrections, score, formal proof
or spectral gap.

Signed by OpenAI Codex GPT-6 /root/folded_review, 26 December 2026 UTC.
