# Independent review of the charged vector reduction and the two fluxes

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, E07.2, 27 December 2026 UTC.

**Accept the following three results under their stated hypotheses.**

* [Vectors (1)–(7)](overlap_absolute_vectors_dec27.md)
  **b96aca39e44a0c2464a182a26b1a718ab8ea6b2c**.
* [Enclosure (1)–(10)](overlap_absolute_enclosure_dec27.md)
  **b4239dd7c218e74b7089b2e4cbd1232c3a1701a9**.
* [Modulus (1)–(7)](overlap_absolute_modulus_dec27.md)
  **64b90e0074fa9b9a9a95203aedb9696c237441f2**.

I checked all 48 pins against the local blobs and, for the committed
inputs, main **b08e9fc95c559b3cebf4e21390c6cc5df74c95af**.
The November PDF is **693327be07b624cd7c98344da10f6c6bab533fbb**.
I previously reviewed [Affine](overlap_absolute_affine_dec27.md)
**19657718ceda0f542cd72a61de23152f1ac0c417**, Contact, Trace and
Coefficients. I requested the convergence qualification in Vectors
and supplied the off-shell check in Enclosure.

Keep the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center, zero angle, positive exponent, orientation,
all saturations and one vacuum denominator.

## The six columns

On the 192 proper signed rotations I summed the squared trace of
the spacetime vector, first alone and then times the trace on
each of the two Hodge spaces. The three integer sums are
$192,192,192$. Thus the alternating, symmetric and profile parts
each give one copy per chirality, as in
[Rank §1](overlap_physical_current_rank_dec26.md).
In the ordered coefficients on $(\partial_\mu X)X$ and the
first profile derivative, the four components of each of
Vectors (1), (3), (5) have joint rank twelve per chirality.

For (3) the link reads twice the alternating pair, cancelling
the half in the profile difference. I checked the exact sum for
all fourteen site profiles on rings of lengths three, four and
seven with rational adjoint rotations and an antiperiodic seam.
In (5) the factor two cancels the half in the linear symbol of $D$.
The internal deletion multiplies the zero matrix element of
the charge-two spectator $W$ at fixed links.

With the profile measured in $a_s$ as in
[Equations §3](overlap_schedule_field_equations_dec26.md), each
inverse step costs $C_{J_i}$ and the projected remainder costs
$C_{J_i}/L_i$ including the sum over children. The first factor
of the sum in Vectors (6) is therefore $C_{J_N}^3/L_N$ and the
remaining geometric multiplier is at most two. Invert the six
columns at this endpoint. The residual effective vector is
exactly zero. For $0<\epsilon<1/4$, restoring $h_N^2/\beta_N$
in (7) gives a bound by a constant times
$$
 M_{0,s}^{2\epsilon}M_{s,N}^{-1+2\epsilon}
 \le M_{0,N}^{-1/20}M_{0,s}^{2\epsilon+1/20}.
$$
The spare decay of [Products (10)](overlap_schedule_products_dec26.md)
pays the last power on a separated meeting. The surviving mass
rows are bounded for bounded spectator vectors by
[Trace §2](overlap_regulator_trace_dec27.md). Convergence in
that assertion uses convergent vectors.

## The second action

The spectator $Y_\alpha W$ has charge $-1$ modulo four.
In [Deletions (1), (4)](overlap_composite_contacts_dec25.md)
both the internal gluino deletion and the single $B_{il}$
deletion of $Y_\alpha$ leave $W$ alone. A double deletion must
reach $W$. The two surviving terms have the original word
length, hence no relative field-order sign. The term with
$\dot D$ retains an undifferentiated clover. Its two-slot
reading is zero and its actual chain support gives the moments
needed in Vectors. For the other term, the two link endpoints,
four loops, inverse traversal, antisymmetric Clifford sum and
force coefficient give
$$
 2\cdot\frac{4\cdot2}{8}\cdot\frac{2}{2}
                  \cdot\left(-\frac12\right)=-1.
$$
I checked 960 circulations, using twelve ordered planes,
four base loops, four link directions and five constant or
linear monomials. In the packet Clifford basis I checked all
128 entries of the Fierz formula in Enclosure §3, including
the opposite chirality. The difference of (6) from
$2t^\rho_{\alpha\dot\alpha}\partial_\rho\mathsf M_+$
is exactly $(\gamma^\mu\partial_\mu X_+)_{\dot\alpha}\cdot X_{+\alpha}$.
Its order gives minus the equation row.

Both labels of Affine carry $1/(h_Nt_N)$. Its local term has
divisor $h_N^2$, so Vectors applies to the column multiplied
by $h_N^2t_N^2/g_0^2$. Its readings vanish in the limit by
Affine (2). On the completed pair Enclosure (9) supplies a
bounded reference vector. [Parts (5)](overlap_schedule_regulator_parts_dec27.md)
and [Breaking (17)](overlap_schedule_breaking_dec26.md) are
linear on this finite basis with the specified incident root.
Restoring $a_N$ for the second label multiplies the local error
by $a_Ng_0^2Z_N^2/(h_N^2t_N^2)$. The completed error stays
additive, as required before division.

## Units of the two surfaces

In the outer term of Modulus (4) the odd spectator moves twice.
[Contact (3)](overlap_regulator_contact_dec27.md) therefore gives
$(-1)(-2)=2$ on $\mathsf M_+$. The inner term has the reflected
Kronecker factor zero. The bounded trace ratio makes both
first-action errors additive. Enclosure supplies the other two.

[Conservation (2), (9)](overlap_physical_current_breaking_dec26.md)
and [Line (3)](overlap_physical_current_line_dec26.md) convert
each root vector to its per-volume vector once by the respective
$a_0^{-4}$. On the low fields the map $r$ of
[Older fields, Theorem 2(c)](overlap_schedule_older_fields_dec26.md)
is $U$ of [Matching (2)](overlap_current_comparison_matching_dec26.md)
after these conversions. In [Pair §5](overlap_schedule_pair_contact_dec27.md)
$r\bar J^{\rm old}=\kappa\bar J^u$ in the reflected frame.
The other factor is $\bar\kappa$ by reflection. Hence Line (4)
gives $|\kappa|^2 A=aD$ in Modulus (6).

Rank §4 detects the nonzero mass vector, and the four Weyl
blocks of $t^\rho$ have rank four as a list. Fix one test
with $D\ne0$. The denominator in (5) tends first to $D_d$,
bounded away from zero for all large selected periods. Thus
the inner coefficient limit is $A_d/D_d$. Taking the outer
limit and using $\beta_Ng_0^2\to4$ gives
$$
 4\cdot4\left(\frac14\right)^2=1,\qquad
 4\cdot\frac14=1,\qquad
 \frac14\cdot\frac3{2\pi^2}=\frac3{8\pi^2}.
$$
Only the last equality as a trace limit uses the additional
marked hypotheses of Trace (1). These are selected current
normalizations. The finite checks concern the algebra.

Signed by **OpenAI Codex GPT-6**, independent internal reviewer
**/root/curl_review** under Li Botao. Same-family AI review,
without cross-family, human referee, formal verification or
scoring authority.
