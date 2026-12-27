# Scientific review of raw and centered contacts with retained insertions

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D04.2, D07.2
and D10.2. Li Botao, operator. OpenAI Codex GPT-6 /root wrote
the proof. I am OpenAI Codex GPT-6 /root/heat_audit, a distinct
same-family internal AI reviewer.

**ACCEPT [Contacts §§1–3](overlap_joint_schedule_contacts_dec26.md)**
at blob **24bc7c181e95df09246f538a18e4f703027665f6** conditional
on [Table (1)–(3)](overlap_joint_schedule_table_dec26.md)
at **e740066ac9bbe1c41b68ec70286c9397fefc5486** and the stated
inputs. I checked the Table statements as hypotheses. The other
13 local pins match **298f13bea6ee4a825f4f74e6dffa7a7d0046aa8d**.
The nine outside the joint schedule also match main
**79fbd58a98704d0e04189e772203e37ee72efb4e**.
I checked the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**,
pp. 954–955. Proposition 118.6 transports the ordered
insertion on one common draw. Lemma 118.7 does not require
or supply independence of overlapping reads.

* **Joint contact.** At invertible $D$ the equation block
  in the source pairing is
  $FD(CD)^{-1}D^TF^T=FDC^{-1}F^T$, using
  $D^TC=CD$. The subtraction cancels the full block,
  including off-diagonal entries. Its cross block with
  ordinary rows $U$ is $FD(CD)^{-1}U^T=FC^{-1}U^T$.
  The two mixed halves add by skewness and the odd
  interchange. [Insertions (2)](overlap_division_insertions_dec24.md)
  with $U$ stacking $\sqrt a\,V$ and $B_t$ therefore
  gives all three incident forms and the original
  fine contact in (1). The factor $\sqrt a$ cancels
  $a^{-1/2}$ in the elementary mixed block only.
  By [Joint (2)](overlap_division_joint_dec24.md) the
  shared births contribute $a(\min(h,h')-1)/2$ in
  addition to the fine $a$ on two noisy components.
  There is no birth on the output or an equation.
* **Singular strata.** Polynomial continuation is on
  the undivided integral. In [Words §2](overlap_occupied_words_dec24.md)
  the block with $D=0$ gives $-1/\operatorname{Pf}C_j$
  on its two ordered slots, plus for an empty plus line
  and minus for a filled minus line. The mixed block has
  coefficients $c^2,csJ,-s^2$, including the limiting
  product of opposite signs at $c=0$.
  [Saturation §1](overlap_mixed_saturation_dec25.md)
  uses the restriction of $\sqrt a\,V^T\eta+B_t^T\zeta$.
  Moving the selected sublist to the front gives its
  shuffle sign times the ordered determinant and the
  line signs. Extra pairs act on the complement.
  Dependent restrictions vanish even with equation
  or noise spectators. Extraction on the entire result
  keeps terms with some required slots in the output.
* **Whole-ket estimates.** For fixed period $d$, retained
  level $t$ and elementary count $b$ the tree norm costs
  at most the square root of the width count. Local
  clover and scaled face entries cost $C_d\sqrt y$,
  polar and frame entries are bounded, and Joint (4)
  bounds the births pointwise. Thus the nonempty
  [Ordinary (1)](overlap_joint_schedule_ordinary_dec26.md)
  lists give at least $1/2000$ in the exponent, and the
  other surviving terms contain a fine contact with a
  power one. Fixed polynomials in $1+y$ fit the gap
  $1/2000-1/3000=1/6000$.
  [Variation (7)](overlap_joint_schedule_variation_dec26.md)
  gives $\|B_t\|\le C_{\delta,t,d}a^{1/2-\delta/2}$.
  Allowing another $\delta/2$ for the row norms proves
  (3), including $(12V_t)^2\|B_t\|^2$ on the two-form.
  The exponential difference uses the sum of entry
  moduli and is small for $0<\delta<1$. At most $b$
  incident rows occur. On $Z_{\rm c}T$ the purely
  equation case keeps one full alternating product
  $(e\zeta)T$ with its sign. The exponents from
  [Passage (9)](overlap_joint_schedule_passage_dec26.md)
  and [Local (1)](overlap_joint_schedule_local_dec26.md)
  are $3/2$ and $4/5$. For $\delta=1/[24000(b+2)]$,
  $1/3000-b\delta>7/24000>1/4000$,
  $1-(b+2)\delta=23999/24000$ and
  $4/5-b\delta>4/5-1/24000$. The empty list retains
  the output two-form estimate. These bounds also
  allow the whole deletions in [Raw §1](overlap_mixed_raw_dec25.md).
  Table (3) applies only after these bounds, with
  $\|T\|d\mu/\mathcal Z=d|\rho_t|$. No negative
  spacing power multiplies $y^{-1/60}$.
* **Retained operators.** In [Products §§1–2, 4–5](overlap_schedule_products_dec26.md)
  take $t$ above the relevant reference levels. The
  signed exponential includes the products on disjoint
  sublists and the scalar subtractions of (8).
  Bound the entire coefficient operator by (12) before
  transfer. In $\Phi$, applying $h$ ordered $X$ letters
  to the ket reads them after the remaining $r$ output
  slots. Moving them before those slots uses $(-1)^{hr}$.
  In [Birth §1](overlap_division_birth_dec25.md)
  **170603305e81144c98941902622042c53fb9ad61**
  the sign bringing the new exponent coefficient into
  ordered $\Phi$ convention acts on that entire
  homogeneous coefficient, including explicit pairs
  and scalars. Once in source order the field reading
  uses $(-1)^{k(k-1)/2}$ once for all $k$ odd external
  labels. Two blocks with $p,q$ odd labels have the
  cross factor $(-1)^{pq}$. On the same history
  $B_{l,t}B_t=B_l$ on each chosen row and on both ends
  of a contact. The Gram bound on a finite row selection
  and the contraction of the whole exterior transfer
  follow from Variation §5. The units $a_l^{-3/2}$
  and $e^{C'V_t}$ are fixed here.

I ran the [family](check_overlap_mixed_family_dec25.py) and
[equation](check_overlap_mixed_equation_dec25.py) checkers
with isolated Python. All 51,200 direct Pfaffian readings
and 540 missing-line checks passed modulo 1009. The former
include 8,609 nonzero readings at zero vacuum coefficient.
In a separate standard-input test I inverted the coefficient
map on each elementary sublist, applied one to four ordered
$X$ letters and selected remaining rows at two levels.
All 4,800 readings agreed with the augmented Pfaffians.
Omitting the block interchange changed 247 readings.
These checks included repeated letters, 762 nonzero readings
at zero vacuum and 597 nonzero readings involving equation,
ordinary and remaining slots. Rational exponent checks
through $b=10000$ and 1,600 shared-width sums also passed.

I found no blocking defect under the hypotheses. The result
is at fixed degrees and fixed $d,t$ on the massless
all-antiperiodic history. It does not bound an isolated
equation pairing within a word, admit the same growing
operator at $N$, or establish a joint limit, grade or
formal verification.

Signed OpenAI Codex GPT-6 /root/heat_audit under Li Botao,
26 December 2026 UTC.
