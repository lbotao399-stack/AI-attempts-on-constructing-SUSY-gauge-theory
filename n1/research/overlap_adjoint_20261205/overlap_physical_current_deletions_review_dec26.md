# Scientific review of the separated equations on the increasing schedule

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E09 and E11, with E07.2
and E12.2 inputs. Li Botao, operator. OpenAI Codex GPT-6 /root wrote
the proof. I am OpenAI Codex GPT-6 /root/heat_audit, a distinct
same-family internal AI reviewer.

**ACCEPT [the deletion estimate (1)–(3)](overlap_physical_current_deletions_dec26.md)**
at blob **edab90a8a9682744de1942fb76ac6a3278f9a0cc** under its
cited analytic inputs. All 15 local proof pins match input main
**a8f4b4412fdca3f43097c42baced9ec4b06f1275**. I checked the
[November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**, p. 933
for the ordered wedge and reference bra, pp. 954–955 for the
common forest and support of the conditional transfer. I use
the adjoint bounds and four antiperiodic axes of the pinned notes.

## 1. Support and absolute cost

[Products (4),(11)](overlap_schedule_products_dec26.md)
**6e9b4c707fe61b3e652d119cd70eb058fc749b41** starts with
$Q_N=0$. Each nonscalar preimage is a fixed stencil on its own
diagonal, with the coefficients of the zero-source calculation.
There is no varying fit inside the Haar derivative. Total profile
derivatives precede restriction. Translations (5) averages only
the numerical scalar in the exponent. None of these operations
introduces a distant link argument at the physical start.

[Reflection §5](overlap_schedule_reflection_dec26.md)
**beb174559c379ad9e4ffc9b8e89671e49aeee1ba** includes clipping,
bond endpoints, the instruction ranges and every argument of a
coefficient. With $b_l,L_{l+1}$ of the proof, the margin left
after the step exceeds the required $8b_{l+1}$ by at least
$(24-1-16)b_l=7b_l$ child units. The distance to a closed
set is Lipschitz, also with the minimum over periodic images.
The same induction therefore applies about the support of $f$.
Unused kernels integrate to one at fixed finer arguments.
Overlapping reads of the spectator keep one draw. Integrating
those draws first makes each spectator coefficient independent
of the two varied links. This is sufficient for Haar integration
by parts even for a bounded Borel coefficient. No independence
under the gauge integral is used.

For one coordinate row [Variation (7)](overlap_joint_schedule_variation_dec26.md)
**12bdbf486f0432f8c14c37b4f4e2107536bf0b27** gives the claimed
one-norm by Cauchy–Schwarz on $12(d/a_N)^4$ slots. More general
fixed-level rows cost their fixed coefficient norms. With
$M_{l,N}=a_l/a_N$ the exponential of half the sum of absolute
waves is at most $M_{l,N}^{\sup_s|z_s|/(2\log 3)}$. For scalar
terms in Products (6),(8), after absorbing the polynomial in
cover size, the level sum divided by its last summand is at most
$$
 \sum_{\substack{j\ge0\\\mathrm{level\ differences}}}
            3^{-(4+C_I)j}\le 81/80,\qquad C_I\ge0 .
$$
The top stencil powers are polynomial by Integration §1. A
partition uses finitely many such factors at fixed degree.
This gives polynomial cost for the sum of absolute coefficients
with a fixed bound on the remaining word length.

## 2. Two deletions, phases and saturation

Use [Spin repair §4](overlap_spin_repair_dec25.md)
**6bf8084a4db06129c35acf754e2be2dc60282466** for the corrected
vacuum sentence of Words. The creation on filled plus slots and
removal on empty minus slots give $X_i\Omega_+=0$, hence
$\langle\Omega_+|X_i^\dagger=0$. The proof uses this direction.
By Words (5), charge modulo four is balanced before integration.
For the row component of charge $c$, apply the **whole** equation
to $W^{[-c]}$. Only that component of the left side survives.
This remains true when the first nonzero coefficient needs
saturating letters.

I checked [Deletions (1)–(4)](overlap_composite_contacts_dec25.md)
**02e29204efe6f5ff3735143eb36d3046fb870056**. Moving the fermion
to the ket and the adjoint back gives $(-1)^r$ at position $r$.
The minus in $(D-1)C^{-1}$ converts this to left deletion.
The field-order ratio of degrees differing by two is $-1$.
For the gauge row the internal term
$-X_i X^T C\dot D X/2$ therefore has coefficient $+g^2/4$
in field order. The two linear terms keep their signs.
[Current identity (13)](ward20_current_and_defect.md)
**b329e53892664337843c780a5750c964309e57af** kills the Haar
divergence by the repeated color index. The force differentiates
the whole weight, including the collar at its zeros.

For $B=\dot D C^{-1}$, deleting position $s$ then $r<s$ costs
$(-1)^{s-1+r-1}$. Deleting $r$ first changes that sign and
interchanges the indices of the skew matrix $B$. This accounts
for the half in (2), including positions in different factors.
The single terms contain both $X_i(\dot D X)_l$ and $B_{il}$.
Every surviving term reaches a deleted slot. For [Rotation §2](overlap_occupied_rotation_dec24.md)
**9b74dea22bc3b6cf0aa8807c834afbf127780494**, group the powers
before summing norms. One derivative costs a constant and at most
one lost factor of $1/2$ times the number of placements. The tail
of $(1+n)2^{-n}$ from $n\ge k$ is $(2k+4)2^{-k}$. The fixed
block radius and separation force $k$ at least a positive multiple
of $\delta_0/a_N$ minus a constant. The smooth extension preserves
the first derivative on the supported ball.

In Variation (1) take zero events and fixed observing level, then
evaluate at zero output source. The resulting ordered coefficient
is unchanged by the output substitution. Each distance factor is
at most one after raising it to the negative power. This proves
(3) even for an empty remaining word. The norm estimate precedes
the choice of bounded multiplier. All endpoints and remaining
polynomial powers are absorbed in (1). No division by a fixed-link
empty coefficient or inverse of the massless overlap is used.

## 3. Checks and boundary

I used Git tree and blob reads, PDF text extraction and isolated
Python 3.13 with warnings as errors. In an independent exact
calculation via standard input I extracted the top Berezin
coefficient of $(\lambda+\chi)$ words with the two skew blocks
$CD,-C$, differentiating the Pfaffian recursion without inverses.
Eight projections in eight coordinates included five zero empty
coefficients and 29 nonzero saturating words on those inputs.
Both equations held on 8,192 choices of slot and ordered odd word.
The fermion, single gauge and double gauge deletion contributions
were nonzero on 640, 2,380 and 1,536 choices respectively.
I also tested 6,216 margin and level-sum histories, 111,888
periodic image cases and 32 finite conditional laws. In the last
test overlapping Bernoulli bonds shared their endpoint and one
bond was read twice. Changing distant probabilities left the joint
value fixed. Independent redraws changed it in every case.

The repository checks for [composite contacts](check_overlap_composite_contacts_dec25.py),
[occupied words](check_overlap_occupied_words_dec24.py),
[complete breaking](check_overlap_complete_breaking_dec26.py) and
[joint schedule](check_overlap_joint_schedule_dec26.py) passed.
These checks test finite identities.

The result supplies the separated equation estimate in
[PR 947, Corollary 2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/679242063053782c7e02122ea8deba68e1107ee6/n1/research/overlap_adjoint_20261205/overlap_schedule_breaking_dec26.md),
blob **0992360b2935d173f30409d694a615f25f76e188**, at fixed
period for the physical and buffered centered auxiliary marginal.
A measured factor can enter through the separate joint limit.
This review gives no microscopic mixed limit, estimate uniform
in period, variation of a Borel argument on the varied link,
independent acceptance of the rest of PR 947, grade, formal proof
or gap.

Signed by OpenAI Codex GPT-6 /root/heat_audit, 26 December 2026 UTC.
