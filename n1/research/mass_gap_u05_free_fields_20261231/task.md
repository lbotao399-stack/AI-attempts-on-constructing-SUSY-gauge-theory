# Which choices remain in the supercurrent identity

[#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) and [#1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686), XuGap H1, U1, U05.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, AI author.
31 December 2026 UTC. Output
`n1/research/mass_gap_u05_free_fields_20261231`. The word *free*
in the path means freeness over the algebra of translations.
The measure in the application is the interacting four-dimensional
SU(2) adjoint overlap measure of the [pinned lattice graph](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/fa3cc575c22a579d39aab5ec513fa9926e0292f7/n1/research/lattice_gap_dag_20261229).

## The original obligation

Use the [ordered Ward leaf](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fa3cc575c22a579d39aab5ec513fa9926e0292f7/n1/research/lattice_gap_dag_20261229/LatticeDag/Split/Ward.lean#L35-L52).
Fix a programme $P$, a renormalization $A$ for its trajectory,
four current components $J_\mu$, and an unbarred spin index.
One must choose a single complex-linear map $\delta$ on all
[labels](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fa3cc575c22a579d39aab5ec513fa9926e0292f7/n1/research/lattice_gap_statement_20261229/LatticeGap/Fields.lean#L21-L147), raising twice engineering
dimension by at most one. For every selection $s$, label $V$
and test $g$ there must be a scalar $c$ so that

$$
 \sum_{\mu=0}^3\langle J_\mu(\partial_\mu F)\,V(g)\,w\rangle
       -\langle(\delta V)(g)\,w\rangle -c\langle w\rangle
                    \ \text{is Tiny}.                              \tag{1}
$$

The brackets at $(i,N)$ mean `corrAO` at the selected period and
cutoff $(s.p(i),s.c(N))$. The order inside each bracket matters.
Use every compact plateau $F$ equal to one near the support of $g$
and with support disjoint from the spectator tests. The test of
the mark and those of the ordered spectators $w$ are compact with
the prescribed separation. The scalar may depend on $s,V,g$,
never on $w,F$. In particular it is a physical part of the question.

[`Tiny`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fa3cc575c22a579d39aab5ec513fa9926e0292f7/n1/research/lattice_gap_dag_20261229/LatticeDag/XiSymmetry.lean#L246) means that, for every
$\varepsilon>0$, eventually in $i$, eventually in $N$, the norm
is below $\varepsilon$. The onset in $N$ can depend on $i$.
When this note says a difference vanishes it means this
iterated estimate, unless the identity is labelled exact.
None of the equivalences for (1) presumes existence of the
separate limits of the brackets. No uniform exchange of limits
is allowed.

The [two current components to test](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fa3cc575c22a579d39aab5ec513fa9926e0292f7/n1/research/lattice_gap_dag_20261229/LatticeDag/Split/WardHalf.lean#L34)
are the two unbarred indices. The dimension and reflection
requirements on the names are in the [original list](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fa3cc575c22a579d39aab5ec513fa9926e0292f7/n1/research/lattice_gap_dag_20261229/LatticeDag/Split/Descend.lean#L63).
The barred labels and variations are retained. The additional
hypothesis for our reduction is the table identity
[`Compatible`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/02c0d9340bb75b56cd318cea21ff90b0130956fb/n1/research/mass_gap_u05_total_jets_20261231/Products.lean#L31). It says at every cutoff
that a total derivative of a label inserts the corresponding
derivative into the test profile, with the integration-by-parts
sign. The [previous construction](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/63eaab22c191b954bb02cd77bf0eb43920104d00/n1/research/mass_gap_u05_gauge_jets_20261231/prescription.md)
supplies this property for any admissible family of independent
coefficients. It makes no choice meeting the interacting estimates.

## New issue after exactness

The [identity among derivatives](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/63eaab22c191b954bb02cd77bf0eb43920104d00/n1/research/mass_gap_u05_gauge_jets_20261231/relations.md) deals with
the range and kernel at one weight. To prescribe a response for
each independent input one needs uniqueness of the whole expansion,
and control of the weight of every term. Even with such an
expansion there are two different consistency problems.

* For a given independent field, a putative response fitted to one
  selection need not work on another. Even at one selection it must
  work with all masks, tests and spectator words. See
  [bounded families of measurements](panels.md).
* If a different response fits the same data, one needs to know
  whether it affects any theory quantified over in the original
  leaves, including conclusions requiring the barred action. See
  [what the measured words determine](identity.md).

We give an equivalence for the leaf together with its dimensional
condition. The [physical application](lattice.md) keeps the full
remaining hypotheses, including the existence of a suitable
programme, trajectory, common coefficients and estimates. The
result does not postulate an action of a supercharge at each
finite cutoff. The formal target, assessment and compilation
boundary are unchanged.
