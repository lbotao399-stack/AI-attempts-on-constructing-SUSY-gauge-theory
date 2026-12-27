# Scientific review of the ordinary signed and variation estimates

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D04.2, D07.2
and D10.2. Li Botao, operator. OpenAI Codex GPT-6 /root wrote
the proof. I am OpenAI Codex GPT-6 /root/heat_audit, a distinct
same-family internal AI reviewer.

**ACCEPT [Ordinary §§1–4](overlap_joint_schedule_ordinary_dec26.md)**
at blob **661f48fbbcb25b807c71b6268f17e5e6370aefa1**
under its stated inputs. All 14 local pins match input
**be2841b74cb766b2e8ef6564069af6b92ae77301**.
The 11 outside the joint schedule also match main
**79fbd58a98704d0e04189e772203e37ee72efb4e**.
I verified the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use the massless all-antiperiodic history of
[Variation §1](overlap_joint_schedule_variation_dec26.md).
Keep physical period $d$, retained level $t$ and original
degree $m$ fixed. This review concerns the deterministic
ordinary rows before restoring noise and contacts.

* **Chiral signs.** In [Square §1](overlap_division_square_dec24.md)
  **d9abbdc1ba3f43b8fa719d4d302433128f12b480**
  the partner of $f_j$ is $\bar f_j J_{\rm spin}$ on the
  same field. With [Words (1)](overlap_occupied_words_dec24.md)
  **72170af7001bbbb355ebe1409d7f09eb4df5b1f1**
  the plus pair gives $a_2^\dagger(-a_1^\dagger)
  =a_1^\dagger a_2^\dagger$. On the ordered full minus pair
  $a_1a_2$ gives minus the empty state. Thus the complete-line
  signs in §1 include $\sigma_j$ for each selected original
  pair as well as the output signs in $\xi_t$. Real adjoint
  transports, scalar seams and the spin-blind column preserve
  the pairing. Conjugation and the two-spin action preserve
  the prescribed bounds and local equivariance.
  [Retained (1)–(2)](overlap_division_retained_dec24.md)
  sums all output occupations in **both** factors. The signed
  estimate applies to $2|A|$ and $2(m-|A|)$ slots, using
  $2^{3V_t}C_{t,d}$ for the empty side. Taking the square
  root leaves $a^{m/2000}$. Splitting chiralities and
  assignments costs at most $4^m$. This covers unequal ranks,
  odd words and a zero microscopic vacuum coefficient.
* **Mixed rows.** In [Joint (1)](overlap_division_joint_dec24.md)
  the physical width $u=ah$ gives
  $u^{5/2}h^{-1/2}=a^{1/2}(ah)^2$.
  The cell factor $h^{-2}$ has unit counting square norm.
  The extra bounded profiles with weight $a^2h^2$ per root
  have squared budget at most $d^4$ per width for unit
  envelopes. Cauchy–Schwarz over widths and sites costs
  $a^{1/2}n^2(1+\log n)^{1/2}$ up to constants. Rays have
  site weight $a^{5/2}$. For $j<m/8$ path rows, leave
  $l=m-j$ local sums intact and apply
  [Local (2)](overlap_joint_schedule_local_dec26.md)
  with $j'=j$, allowing coincidences. The power before
  the arbitrary loss is $2l/5-3j/2\ge13m/80$.
* **Root rotations.** For $j\ge m/8$ the change of variables
  in [Combined §2](overlap_division_combined_dec25.md)
  holds kernel by kernel including repair. The signed
  complete-line row is invariant since at each site the
  spin pair summed over color is orthogonally invariant.
  Each adjoint local column contracted with its letter
  is invariant, including the prescribed deficient-rank
  cases. This holds at crossings and at path roots.
  An unmatched root leaves a single adjoint whose Haar
  mean vanishes. Take absolute values only after this
  step. For a class of size $r\ge2$, counting
  $\ell^r$ norms are bounded by counting $\ell^2$ norms.
  A fixed anchor uses a point mass. The number of
  partitions is at most $m^m$. Independent uniform
  positions now express the counting sums.
* **Passage.** The actual descending, four-run, six-run
  and rounded ray paths are coordinate-monotone on the
  prescribed lifts. For a qualifying endpoint in §3 the
  stretch from $D_*$ to $2D_*$ steps back stays at least
  $D_*/4$ away from it up to end bonds and at least
  $8D_*$ from other paths and local sites. Fixed stencils
  miss it. The chosen bonds occur once. Thus
  [Passage (6)](overlap_joint_schedule_passage_dec26.md)
  with segment choice $u=m$ applies before the integral
  is bounded in modulus. The gain $a^{8m}$ pays for
  $a^{-3m/2}$ and every fixed polynomial in $1+y$.
* **Two cycle estimates.** In the absence of a passage,
  monotonicity bounds the length of a target path in the
  enlarged box by $C h_i$ per lift. Only boundedly many
  lifts contribute. The cost at a fixed target is bounded
  by $C(D_*/h_i)^3\le C'a^{9/40}$, with fourth power for
  short length or a point. Deleting one arrow per cycle
  leaves at least half the tests. Integrating sources
  with no incoming edge first gives $9m/(40\cdot32)$
  in the probability exponent for at least $m/16$ large
  paths. Separately, in the distance estimate (5) the
  cap $M_{t,N}=a_t/a$ gives
  $M_{t,N}^{-ps}\le(d/a_t)^{ps} h_i^{-ps}$.
  Periodic shell sums at fixed target give $C h_i^{-ps}$
  for each leaf and the same bound for the Hilbert–Schmidt
  norm on each cycle edge since $2ps<4$. The trace bound
  needs only two such factors and every cycle has at least
  two. The additive one in the distance handles coincidences.
  With $s=6/5$ the probability exponent is divided by six.
  A small path instead gives $1/2-(2-p)/8>2/5$. Fewer
  than $m/16$ large paths force at least $m/16$ small ones.
  Both alternatives leave at least
  $(9/7680-10^{-9})m>m/2000$ before fixed logarithmic
  costs, including the width choices.

I used Git hash checks and isolated Python via standard input.
Using the [square checker](check_overlap_division_square_dec24.py)
and its [word routines](check_overlap_occupied_words_dec24.py)
I checked 7,680 signed pair evaluations and 1,920 retained
identities modulo 1009 with two output lines. Of 374 nonzero
identities, 244 had zero vacuum coefficient and 158 had odd
original degree. Dropping the original signs changed 164
results. Dropping the output sum from one factor changed 329.
I also checked all 50,069 arrow choices through six large
vertices with one terminal alternative and the rational
exponent bounds at threshold counts through degree 1,024.
These finite checks supplement the analytic argument.

I found no blocking defect. Bounded measurable spectators
are allowed after (1). The cancellation in (2) requires its
stated spectator restriction. This result gives no variation
estimate for resolved spectral pieces, no uniformity in
$t,d,m$ and no full joint limit, grade or formal verification.

Signed OpenAI Codex GPT-6 /root/heat_audit under Li Botao,
26 December 2026 UTC.
