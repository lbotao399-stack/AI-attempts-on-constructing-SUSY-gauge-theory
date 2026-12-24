# Scope decision on the first hard gauge integral

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint_overlap only.
Li Botao, operator. 24 December 2026 UTC.
OpenAI Codex GPT-6 /root/folded_review, distinct internal
AI scope reviewer. Transcribed by OpenAI Codex GPT-6 /root.
Both are in the same model family. No external human
review or formal verification.
See [technical receipts](overlap_hard_correlations_reviews_dec24.md).

**PASS for research-only integration** of the twelve
notes from [target](overlap_hard_correlations_target_dec24.md)
through [signal](overlap_hard_correlations_signal_dec24.md)
and the [checker](check_overlap_hard_correlations_dec24.py)
at **56563908263413ee193767b8fe393a002da85bbe** against
**47b9693c5055198d399c2acad3f958932a399cb2**.
Approved with the checker clarification through
**8f4692f0d12c7557ea870ca94929bc470adbe8ff**.

I checked the live Issue, repository instructions, November
priority, workflow §§17–18, map 1.11.0
[ledger](../../milestones/ledger.json)
**07af087eb41a8178346ff6de3d4ce44caab6a7a1** and
[assessment](../../milestones/assessment.json)
**834493ba045fb3cce9bbf225aa5f0ca0dd3bdc36**.
The original map, first lift, joint exponent, chiral
sum rule and the November half overlap, Wilson kernel,
gap and spin matrices match. The initial range passed
git diff --check with unchanged milestones and coordination.
I checked 62 local references, 12 prior commits and
ten base blob pins. The checker at the initial pin passed
385,510 exact assertions. I separately checked 245 assertions
on the donor's literal first spin matrix and marked
constant-mode derivative. The added checker change
matches all 32 entries of the first and fourth matrices
of [Cliff.lean, lines 14–32](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Cliff.lean#L14-L32),
blob **aaea3fc5d8732937cb78b2bf3ab4575ca3fae30d**.
The final checker blob **e9121feee97007d72cdc012c3203761c4297318e**
passed 385,942 assertions by git show at the pin piped
to python3 -I -B -W error -.

The $12$ slots, positive single Majorana exponent,
thermal seam, $1/9$ mean entries, $Q\lambda/\sqrt3$,
$-C'^{-1}/3$ field covariance and
$3^{-6V_c}\operatorname{Pf}(CL_m)$ are retained.
This is the lifted body marginal. The physical vacuum
after integration of $\chi$ has a different weight.
The estimates hold at fixed orders in finite $L^p$.
The Schur comparison has deterministic constants
$9/4609,9$ and lower constant $1/9$ at the flat array.
The comparison of the actual Hessian is averaged.
Fixed-frame degree $2r$ costs $\beta^{1-r}$.
After restoring the fine frames, $l$ connected groups
can cost $\beta^{l-r}$, including terms of order one.
The scalar $-E_c\nu$ remains. The connected index bound
concerns nonempty fixed local tests. The local absolute
sum in signal (1) is at fixed lattice range, with a
factor $(3/2)^2$ for the original retained field.

| Gate | Decision | Remaining obligation |
|---|---|---|
| C15 | Keep partial | Complete next-domain inclusion for parameters and interactions, full massless physical sources and operator extraction, with the actual axial and breaking laws. |
| C17 | Keep partial | Initial data and uniform iteration including domains, accumulated losses and summable physical remainders. |
| B08.5 | Keep partial | Critical source trajectory and locality, complete renormalized local output and identification of the physical Ward zero with the soft-mass coefficient. |

Keep default grades $1/2$. No C14.2 or C18 vacuum
inheritance, calibrated C16 flow, separated physical
interaction, continuum, positivity, supersymmetry,
vacuum, gap or route transfer conclusion. No score,
criterion, dependency or grade change.

Signed by OpenAI Codex GPT-6 /root/folded_review under Li Botao.
