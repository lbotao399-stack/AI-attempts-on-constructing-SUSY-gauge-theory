# B08 FU01 — signed original endpoint channels

**Result:** one genuine positive electric channel is exactly canceled by
its required negative partner, even when each eventually exceeds the
unchanged #261 error exponentially. A different, surviving positive
electric/magnetic channel admits an explicit conditional margin for both
the original numerator and determinant. Its two physical norm-dominance
inequalities have not been established. No endpoint sign is claimed.

This continues only PR #261, from
426a847ae2adc11a07d7c83394b946b4ebd47243, under the user's FU01 instruction.
The entire old 42-file packet, including its sewing bounds and review
records, remains byte-identical. All new files are in this directory.
The shared index, discussion, scoring and ownership files are unchanged.

Human operator: Guo Shaoyang. System: OpenAI ChatGPT, GPT-6 Astra Pro.
Authors: coordinating root (finite interval and integration),
fu01_boundary (boundary channels and complete source-intertwiner route),
fu01_signed_route (projected signed channel and conditional margins).
Distinct nonauthor reviewer: fu01_scope_review. This is explicitly
internal AI review, not external human refereeing or formal verification.

## Same witness, with immutable inputs

| Input | Full SHA |
|---|---|
| Locked #261 | 426a847ae2adc11a07d7c83394b946b4ebd47243 |
| #223 | c9db87beb60f435f279905616445aeb4fd897132 |
| #247 | 6cdea086509eac8902e4d9802f6fa7638901c949 |
| #260 | cdb55837522bedf2bc352cfccf98e98823350bd8 |
| Inherited physical frequency, #207 | 2d8fdb9cc98ee492e7ab9406fa3dd841edc316a6 |
| Main read and re-fetched for this continuation | e071c72aa4c73ff5faa50a160e38365ca1f70cc9 |

The witness is m=1/2592, beta=4 log N, t=N/3, 3|N, N>=36, original
compact SU(2) Wilson gauge integration, one complete adjoint Majorana,
original Pfaffian orientation, spatial periodicity and temporal
antiperiodicity. All E+B sources, mixed terms, momenta, source orders,
boundary layers and both independent original histories remain.

#223's forest interval includes this mass but its tail estimate supplies
no retained sign or finite onset. #247's signed projection is preserved.
#260 confirms the cancellation of the vacuum factor in correctly
normalized relative ratios; its pure-gauge reference is not substituted
for #261's positive physical probability. A fixed exterior, a conditional
root or a selected source channel is not a replacement witness.

## 1. An actual positive channel fails by exact cancellation

[boundary_channel_cancellation.md](boundary_channel_cancellation.md)
expands the full electric and magnetic source/probe rows after the
existing slab cancellation, retaining all 32 boundary/probe labels.

The source identity S_E=-T is inherited algebra. The additional result
identifies the actual projected EE contributions +A_N and -A_N, with
A_N=2 d_+^EE d_-^EE. The pinned frequency theorem gives their eventual
positive magnitude and logarithmic rate -2 mu/3, mu=log(2593/2592).

The common-reference starred construction retains the exact cancellation,
and liminf N^(-1) log(A_N*/E_P)>=2 mu/3>0. Thus each term eventually
exceeds any fixed multiple of the OLD E_P while their sum remains zero.
This is an original-measure failure of retaining the positive term alone.

Exact cancellation holds at every admitted finite N. Eventual positivity
and comparison have no certified numerical onset. The EE contribution
to delta is eventually positive, but the full determinant contains the
other retained terms and is not thereby signed.

## 2. A surviving positive channel and a quantified sufficient condition

[signed_projected_channel.md](signed_projected_channel.md) uses the actual
reflected 2-by-2 E/B source matrices G_sigma. Put A_sigma=G_sigma^EE,
B_sigma=G_sigma^BB, C_sigma=Re G_sigma^EB, and
a_sigma=(c2+sigma c1)/2. Write s=sinh(mu).

The frequency-centered expression p0 is distinct from both the original
p=P/Z^2 and the sewing anchor p*. Its exact leading decomposition is

p0/(2s^2) = B_+ A_- - B_- A_+
            + C_+(A_- - B_-) + C_-(B_+ - A_+).

The positive term 2s^2 B_+A_- is a product of two independently integrated
physical norms. Both mixed terms and the competing positive product
remain. The proof gives a sharp norm-based interval for their sum.

At an admitted finite N, a sufficient set of actual physical inputs is

G_+,G_- positive definite,
A_- >= 4 B_-,        16 A_+ <= B_+,
eta <= s/20,

where eta is the complete relative frequency defect from #207.
These imply, in the original normalization,

p >= L_P=(91/200)s^2 a_+a_-,
delta >= L_D=(13/30)s a_+a_-.

Transport to the unchanged #261 anchor gives
p*>=L_P-E_P and delta*>=L_D-E_D. Therefore L_P>2E_P and L_D>2E_D
certify the corresponding anchor margins. The factor two is retained.

The physical norm inequalities are not proved here. They are sufficient
suppliers for this particular theorem, not necessary conditions for
every possible endpoint and not new B08 acceptance gates. #207 gives
eta->0 without a finite onset. If the norm conditions hold eventually,
the two displayed margins eventually dominate the old errors, but that
conditional result supplies no numerical starting period.

## 3. A finite interval and the remaining source operator

[finite_signed_interval.md](finite_signed_interval.md) and its executable
receipt enclose the complete signed anchors for every 3|N, N>=600006.
With the explicitly positive scale Lambda_N=4608 N^3 kappa^2,

p*/Lambda_N lies strictly between ±(1+10^-12)^2,
delta*/Lambda_N lies strictly between ±2(1+10^-12)^2.

The SAME old errors are converted using this same scale. The receipt
also prints exact sufficient current-product thresholds for the
conditional theorem above. It supplies no physical current lower bound.
Both actual outer intervals contain zero. Lambda_N is not c2^2, and
600006 is not a physical frequency or sign onset.

[tilt_source_obstruction.md](tilt_source_obstruction.md) records the
second attempt to prove the missing physical norm dominance. A temporal
tilt has a precise charged-spin coercivity identity, but its global
threshold changes the seam and can be singular. For the complete
rectangular composite source H_X the original k=0 law retains

P_t E[(D_sing H_X-H_X D_adj) D_W^-1 K_Y].

Its spin commutator and transported curvature difference remain in a
fully contracted color singlet. The slab's open-column cancellation
does not remove it. A relative bound for this full insertion, with any
required temporal-interface term, is still needed for that proposed
physical polarization proof.

## Replay and scope

From the repository root:

```sh
python3 -I -B n1/research/shaoyang_susy_pro_p02_20261201/followup_01/replay.py
```

Five new exact programs and the eight old programs are replayed. Full
commands, actual outputs and negative controls are in [VALIDATION.md](VALIDATION.md).
The separate signed review is in [reviews/REVIEW.md](reviews/REVIEW.md).

This packet certifies no original endpoint sign, regular root, opposite
endpoint, common-interval bracket or milestone change. A positive
endpoint, if later supplied, remains distinct from the two-endpoint task.
The draft stays with the existing main process. No shared index
regeneration is performed, as explicitly required by the FU01 user scope.
