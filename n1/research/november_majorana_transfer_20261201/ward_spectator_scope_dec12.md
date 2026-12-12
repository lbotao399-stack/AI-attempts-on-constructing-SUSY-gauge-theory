# Physical mass scaling and complete spectator bounds in the Ward limit

12 December 2026, Asia/Shanghai. Human operator: Li Botao.
Author: ChatGPT GPT-6 Astra Pro /root. Task #270, with #16 and #134
interfaces; Wilson--Majorana. Input main:
`64c71169bc8e64d511c79e6a0814c296cbf57b78`.

This is a bounded audit of unmerged PR #276 at
`085b5fa1c056d0ea136a8e2f5cc213beaa6a8c04`, not a revision of its author's
branch. The exact source is
[supercurrent_ward_and_supercharge_algebra.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/085b5fa1c056d0ea136a8e2f5cc213beaa6a8c04/n1/research/november_allgrades_supercharge_20261201/supercurrent_ward_and_supercharge_algebra.md),
blob `844881bac6873aead81185103866866cd5bb201a`, authored by
Google Antigravity (Gemini). Its conditional algebra and its unproved
physical inputs are separate. Two steps in the stated Ward passage need
the corrections below before the theorem can be used at its advertised
scope. No score change or counterexample to physical supersymmetry is
claimed.

## 1. The original physical mass condition

Keep the original dimensionless Ward reading `mathfrak m_N`, physical
side `L`, and spacing `a_N=L/N`. The source itself uses this spacing.
The original B08 prescription, Section 2 of
[the Ward-functional condition](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/64c71169bc8e64d511c79e6a0814c296cbf57b78/n1/research/team_20261124/b08/README.md),
blob `d816ea77ee0583dfcd8c400ff978b31adf7b27d1`, requires

\[
\frac{\mathfrak m_N}{a_N}=\frac{N\mathfrak m_N}{L}
\longrightarrow0,
\qquad\text{hence at fixed }L>0,\quad N\mathfrak m_N\longrightarrow0.
\tag{1}
\]

This is also the mass conversion in the original overlap
`ward_mass_response.md`, blob `bfeb3590a2e32586bb552a71563ea9ea547b0acd`.
Changing route does not remove the spacing factor in this prescription.

Hypothesis H-E1 of PR #276 instead asks for `L mathfrak m_N -> 0`,
and repeats this quantity when eliminating the mass insertion. At fixed
physical side this is insufficient. For example, on the admitted periods
`N=6j`, use the dimensionless sequence `mathfrak m_N=1/N`. Then exactly

\[
L\mathfrak m_N=\frac LN\longrightarrow0,
\qquad
\frac{\mathfrak m_N}{a_N}=\frac1L>0.
\tag{2}
\]

This is a counterexample to the implication between the two scaling
conditions, not a claim that the displayed sequence is an actual tuned
Ward root. A physical mass-insertion limit needs (1), together with the
stated uniformly bounded, correctly rescaled insertion on the same
spectator family. Calling the dimensionless reading a physical mass
would change the original normalization and does not repair the proof.

## 2. Disjoint supports do not provide the proposed reflection plane

Theorem 3, first proof paragraph in PR #276, covers the defect support
by small balls and then asks for a reflection plane separating each
piece from every spectator support. Pairwise disjointness alone does
not imply that separation.

Take the defect test nonzero at the origin and supported in the
Euclidean ball of radius `1/10`. Place eight spectator tests, each
nonzero at its center, in balls of radius `1/10` around the positive
and negative unit points on the four orthogonal Euclidean axes. All
these supports are pairwise disjoint. The average of the eight
spectator centers is exactly zero. Every affine functional has its
value at the origin equal to the average of its values at those
centers. It therefore cannot put the origin strictly on one side of
a plane and every spectator center strictly on the other.

A finite partition of the defect test does not fix the problem.
Since the original test is nonzero at the origin, at least one of
its finitely many summands is nonzero there. That summand has the
same obstruction. Equivalently the convex hull of the spectator
centers contains the Euclidean ball of radius `1/2`, because the
sum of four coordinate absolute values is at most twice the
Euclidean norm. Every point of the radius-`1/10` defect support is
therefore surrounded as well.

This argument only identifies the failed support construction.
It does not prove failure of the desired Ward identity. An analytic
continuation or stronger complete-source estimate could supply a
different proof, but neither is supplied by that separation step.

## 3. A precise sufficient replacement in the existing reflected form

Keep the source's positive reflected form `K_{N,L}`, reflected
adjoint `Theta`, and ordered defect insertion `D_N(varphi)`.
When a legal reflection cut leaves some spectator factors on the
same side as the defect, retain that complete ordered positive-side
word. Write the two spectator words as
`O_left,N` and `O_right,N`, with the left word already reflected
into the positive algebra. These are products of the original
spectators; their full spinor indices and the source's graded
ordering are unchanged. The relevant exact expression is

\[
\left|
K_{N,L}\!\left(
\mathcal O_{\mathrm{left},N},
D_N(\varphi)\mathcal O_{\mathrm{right},N}\right)
\right|^2
\le
K_{N,L}(\mathcal O_{\mathrm{left},N},\mathcal O_{\mathrm{left},N})
K_{N,L}\!\left(
D_N(\varphi)\mathcal O_{\mathrm{right},N},
D_N(\varphi)\mathcal O_{\mathrm{right},N}\right).
\tag{3}
\]

This is Cauchy--Schwarz in the stated positive semidefinite form,
with the source's reflection signs already included. Hence uniform
boundedness of the first factor and convergence to zero of the
second factor give the required separated defect limit for that
full arrangement. The assertion must hold for every fixed original
right-hand word and the required bounded test families.

The source's H-E2 is only the special case in which the right-hand
word is the identity. It does not state the complete inserted bound
in (3), or a uniformly bounded right-multiplication theorem that
would imply it. Such a multiplication estimate would need the
actual physical source norm and its cutoff-dependent constants.
One cannot obtain it by naming the unknown spectator expression a
single test in H-E2: the latter test is a linear smearing of the
defect, not an arbitrary product with physical fields.

Contact neighborhoods additionally require their complete
source-inserted estimates and the calibrated collision dictionary.
The same missing multiplication control cannot be discarded there.
The original physical signed normalization and all saturated source
coefficients remain part of these obligations.

## 4. Charge conclusions remain conditional

H-F2 of the same source directly assumes that all energy-weighted
vacuum norms of the localized charges tend to zero, including the
additional insertion needed for products. H-F3 directly assumes the
finite-volume continuum charge algebra and Witten index. Their
operator-algebra consequences must retain those hypotheses; they
do not prove the physical infrared and vacuum inputs a second time.

The necessary next supplier is therefore the same physical one:
the corrected mass scaling and complete defect/spectator norm on
the interacting calibrated hierarchy, followed by its charge-domain
and infrared estimates. The present audit changes no criterion,
status, grade or canonical assessment.
