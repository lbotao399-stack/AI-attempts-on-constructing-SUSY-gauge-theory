# The charged bilinear detects the gluino variation separately

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap E12.2, operator Li Botao, OpenAI Codex GPT-6.
Input [e2fc2681](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e2fc2681774adf8dee2a0175cefb03b0f4b91b61).
This is the test in the [scope decision](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1568#issuecomment-8182894561).

## 1. Vary the original letter

Keep the hypotheses, all physical lists, sampling law and successive
limits of [Chain §1](../../overlap_e12_physical_draw_actions_20261229/chain.md).
Use its $L$ for the gluino shift and $G$ for the link tangent. Thus
$L+G=Z_N g_0 Q_\epsilon/(h_Nt_N)$, with the bare coupling $g_0$,
current multiplier $Z_N=k_1/(a_N\Lambda_N)$, lattice spacing $a_N$,
current scale $a_N\Lambda_N$ and the slot and connection weights
$h_N,t_N$. The positive profile derivative has multipliers $-1,-q_N$.
Take the plus output of [Contact (1)–(3)](../overlap_regulator_contact_dec27.md),
with commuting spin profile $\epsilon$ and row $f=\epsilon^T C$.
Use $C$ for the charge matrix, $P_\pm$ for the chiral projections,
$F$ for the original clover, and the adjoint metric for the color dot.
Write $g$ for a scalar test.

In field order keep the mass label of
[Trace (4)](../overlap_regulator_trace_dec27.md),
$a_N\mathsf M_\pm[g]/\beta_N$, with the inverse coupling **before**
the collar subtraction. This label is the sum over sites with weight
$a_N g/\beta_N$ of $\psi^T C P_\pm\psi/2$, where
$\psi=\lambda+\chi$ is the original gluino plus the independent centering
letter of [Words (2)–(3)](../overlap_occupied_words_dec24.md).
Hold $\chi$ fixed. The uncentered label is obtained with $\lambda$
alone. Its self-contraction changes a number only. On a longer list use
the entire centering polynomial including cross contractions.

Since $C^T=-C$ and $P_\pm^TC=CP_\pm$, the left derivative of the
quadratic form is $CP_\pm\psi$. The second term of the product
differentiation has a minus and transposition gives another minus.
The transpose of the Clifford bivector in
[Finite (2)–(4)](../full_amputated_susy_contacts_dec07.md)
satisfies $\gamma(F)^TC=-C\gamma(F)$. Hence, with $X$ the centered
letter in the field-order reading of Contact (2),
$$
\begin{aligned}
 G\left(\frac{a_N}{\beta_N}\mathsf M_\pm[g]\right)&=0,\\
 L\left(\frac{a_N}{\beta_N}\mathsf M_\pm[g]\right)
   &=-2\delta_{+,\pm}\frac{Z_N}{\beta_N}
                    [\gamma(F)X_+](fg)\\
   &=-\delta_{+,\pm}\frac{k_1}{\beta_N\overline{\hat u_2}}
       \sum_{\substack{\mu=1,\ldots,4\\\mathrm{Euclidean\ metric}}}
                 \gamma_\mu\bar J_{\mu,N}(fg).
\end{aligned}                                                     \tag{1}
$$
The spin contraction by $f$ in the two expressions is the same.
Here $\delta_{+,\pm}$ selects the plus label. The bracket includes
$a_N/(h_Nt_N)$, as in Contact (2). In the last line $\bar J_N$ is the
reflected current and $\hat u_2$ the second fitted current coefficient.
Indeed [Matrix (1)](../overlap_original_current_matrix_dec27.md)
has $\gamma\cdot S=0$ and $T'_\mu=\gamma_\mu\gamma(F)X/2$.
The trace of the latter gives $4/2=2$. Apply Trace (3) and cancel
$a_N\Lambda_N$. This calculation is at the **single varied insertion**
before integrating it or taking any flux. There is no division by
a gauge-field-dependent Pfaffian. For the other chirality use the
reflected formula with the original spin frame and conjugate coefficient.

In particular an operation which vanishes on all marked physical
arguments cannot be this shift. We now compare them quantitatively.

## 2. Equality to the current contact with its sign reversed

In the convention of [Marks (1)–(3)](../../overlap_e12_physical_draw_actions_20261229/marks.md)
let $k_N^{V_J}$ be the positive-derivative current block. For a
singleton weight-three input its top is $9/2+3-4=7/2$.
The output is odd. There is no scalar, no lower field, no positive
normal jet and no null field at that top, by
[Null (5)–(6), Lemma 2](../overlap_schedule_null_operators_dec26.md).
In particular the plateau determines this block on **every** test,
by restriction to the diagonal. No assumption about contact-free
products off the plateau enters that step.

Read (1) in the same physical coordinates as this block. Both vectors
have successive limits. For the input use Trace (4) and
[Matching (1)–(2), (6)–(7)](../overlap_current_comparison_matching_dec26.md).
For the output use Matrix (1)–(2), its convergent current vectors,
and Trace (5)–(6). In the notation $A,B$ of Trace §3 one has
$$
 \lim_d\lim_N\frac{k_1}{\beta_N\overline{\hat u_2}}=\frac AB\ne0,
 \qquad
 \left|\frac AB\right|=\frac{2\pi^2}{3}                            \tag{2}
$$
where the magnitude uses the additional marked coupling estimate of
Trace §4. Only the nonzero finite ratio is needed below.

To check the vector identification, let $W$ run over the separated
detectors for weight $7/2$ and put the test of the current equal to
one near $g$, zero near $W$. There is no current derivative on the
mass support. Equation (1) tested beside $W$ is the negative of
the first term of Trace (5) without its relative error on the plus
label. On the minus label the corresponding leading term vanishes by
Contact (3). In both cases the remaining terms tend to zero. Indeed
every relative error of Contact (3) multiplies the bounded field
$Z_N[\gamma(F)X_+]/\beta_N$ by (1)–(2) and Matrix (2).
The errors against the finitely many detectors are additive after
this bound. The same proof works with the actual convergent mass
vectors, by expansion in the fixed two-dimensional basis.

Thus the limits of (1) and of the negative current singleton agree
against every detector. By injectivity in Null (17),
$$
 \lim_d\lim_N
 \left[\,L\left(\frac{a_N}{\beta_N}\mathsf M_\pm\right)
       + k_N^{V_J}\left(\frac{a_N}{\beta_N}\mathsf M_\pm,0\right)
 \right]=0                                                        \tag{3}
$$
as **physical vectors**. The zero after the comma is the normal
jet index. At each sufficiently large fixed $d$ the same comparison
holds with the fixed-period limits, using the fixed-period rank in
Null §2. Equivalently one may take the successive limits in (3)
using the limiting detectors only. Nonvanishing follows already on
the detector with $B\ne0$. Trace (4) and Matching give two independent
limiting inputs, so both columns of the charged mass space are
determined, with all mixing of the two charges retained.

## 3. Insert the answer on a product

Let the physical argument just tested be $i$. Use the actual completed
product with the field on the last line of (1) in position $i$, on
the diagonal test $fg$, and the remaining labels unchanged. Include
the graded shuffle for the odd variation, i.e. the sign for passing
the preceding odd fields. This is the contribution of the **exact
incident set** $\{i\}$. It allows arbitrary further physical labels
and measurements even when their supports coincide. It need not
equal the contribution of all incident sets containing $i$.

Here is the justification for using (3) with these spectators.
In fixed physical bases the difference on that incident set is
bounded by the vector difference in (3) times the finite sum of
the norms of the unvaried completed products on the basis vectors.
Use [Bounds §§2–3](../../overlap_e12_physical_draw_actions_20261229/bounds.md)
on this list, first at fixed $d$, then on the local period tests.
The same substitution gives the corresponding limiting unvaried
products by [Measured (1)–(3)](../overlap_gap_ward_measured_dec27.md).
This argument uses a fixed finite sum of **whole** products. It
would fail if an unbounded individual counterterm were multiplied
by a relative error from Contact alone. It includes every scalar
change of the resulting products and uses the original common
measured coefficient. On joint tests use diagonal restriction
before the Fourier expansion of Bounds. Repeating this on the
restrictions gives one prescription on all sublists.

For a list consisting solely of weight-three bilinears, any larger
incident set $A$ has odd output and top $9/2-|A|\le5/2$.
It has neither field nor scalar. Thus on a list of charged masses
the singleton calculation gives the complete physical action,
also at coincidence. The independent centered form gives a check.
The only nonsingleton terms of their physical exponent are numbers
by [Low contacts (1)](../overlap_current_comparison_contacts_dec26.md).
The two derivatives annihilate these numbers. On replacing one
bilinear by the ordinary field in (1), a block joining this field
to any other such bilinear is odd and has top at most $5/2$.
Consequently the corresponding bare differentiated product already
has exactly the required completion. This last argument concerns
the polynomial factor at microscopic birth. Measurements continue
to use their own retained prescription.

## 4. Finite correction of both rows

There is an explicit change of [Action (1)](../../overlap_e12_physical_draw_actions_20261229/action.md)
implementing (1) without touching the current, the elementary
operations or any empty mark. In the reference scheme use the
actual two moving mass vectors as a basis on the charged sector.
They are invertible with uniformly bounded inverses beyond the
successive thresholds by Contact §4 and Matching. On each such
singleton replace the block $k_N^L$ of Marks (1) by (1). With
$\Delta$ the gauge change of
[Schemes §3](../../overlap_e12_physical_draw_actions_20261229/schemes.md)
this requires exactly
$$
 \Delta=\frac{k_N^L-L(a_N\mathsf M_\pm/\beta_N)}{q_N},
 \qquad
 (k_N^G,k_N^L)\longmapsto(k_N^G+\Delta,k_N^L-q_N\Delta).
                                                                    \tag{4}
$$
This expression is evaluated on each basis input and extended
linearly. The old $k_N^L$ tends to zero, $q_N\to1$ and (1)
converges, so (4) is bounded. It is determined by the raw derivative
and the unvaried product, prior to the comparison with the current.
Since $k_N^G=-(k_N^{V_J}+k_N^L)/q_N$, the new gauge singleton
tends to zero by (3), as required by the **independent** first
line of (1). There is no assertion that the old $k_N^L$ had this
value. In particular assigning the whole current to the gauge
variation fails this test of the old prescription.

Insert (4) with its genuine complements as in §3 on every list.
For the ordered six parts use $-e_N^j\Delta$ on part $j$ of
[Conditional (6)](../../overlap_e12_physical_draw_actions_20261229/conditional.md).
Their sum is $(1-q_N)\Delta$, the change of $G+L$. The change of
$-L-q_NG$ vanishes identically. Thus both finite relations hold
with the old unassigned remainder. The change of products acts
on the difference (4) by conjugation under Schemes (1), including
the scalar derivative. In a new scheme this can produce higher
contacts. A curl still contributes zero and the common flux
conversion of Action §2 applies to both rows. In particular the
normalization (2) used the original current units.

Equations (1)–(4) fix this part of the allocation independently.
They do not infer the corresponding statement on a higher
weight by counting letters through an interacting quotient.
