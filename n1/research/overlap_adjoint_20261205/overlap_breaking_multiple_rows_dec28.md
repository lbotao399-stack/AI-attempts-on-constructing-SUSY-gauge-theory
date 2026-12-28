# A simultaneous expansion at the microscopic level

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2, E08.2 and E10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input main **099b60a8552f05b6741ddae4538ebc90348ce12e**, with the
[one-row estimate](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/5037e2d94b340c8c76e82d4bbb906e989829982a)
at **5037e2d94b340c8c76e82d4bbb906e989829982a**.

Keep the selected massless adjoint Majorana half-overlap,
periodic SU(2) gauge links, four antiperiodic spin axes,
trivial imposed center, zero angle, the smooth collar,
the positive exponent, orientation and single original
denominator. Retain the hypotheses of the cited adjoint
estimates and their [November input](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use the increasing schedule with its almost-every-coupling
and zero-energy selections. Take the cutoff limit at
each selected period before the period limit.

* [Startup (1)–(5)](overlap_breaking_multiple_start_dec28.md)
  **331309faac151c79ba11f209c61ef911813e6c78**.
* [Rows (1)–(3)](overlap_complete_breaking_dec26.md)
  **5a929d45142dc5b2042a37236fb186f63c0bc7cb**.
* [Projection (1)–(4)](overlap_curvature_projection_dec27.md)
  **dc0b08dd826d19f136e698d31c973742f24b7e44**.
* [Scalar (1)–(4)](overlap_equation_scalar_dec28.md)
  **79e6063d5b4a42716f1f194a244271719432d972**.
* [Single (1)–(6)](overlap_equation_products_dec28.md)
  **c4b120b2973f67b1abafc546cf7f96de0f134bde**.
* [Endpoint (1)–(4)](overlap_deletion_scalar_dec28.md)
  **6e605e09e924e816c5b2839b5e166a61bc95f332**.
* [Contacts (5)–(9)](overlap_equation_contacts_dec27.md)
  **6cedeb16068724934f00b64d74d5d7a1912d32c1**.
* [Breaking (8)–(12), (16)–(16a)](overlap_schedule_breaking_dec26.md)
  **0992360b2935d173f30409d694a615f25f76e188**.
* [Parts (1)–(3), §2](overlap_schedule_regulator_parts_dec27.md)
  **c842152274a6436ce4f478aa7aa5ff5cf396eec9**.
* [Products (2)–(7)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Matrix (1)–(3)](overlap_original_current_matrix_dec27.md)
  **acf29996bf35b5d5b40bd7b2b3ae0c87598527e7**.
* [Deletion §2](overlap_retained_deletion_dec28.md)
  **7ca6b569683ff28e9a5744b371f5eec95c9c5f27**.
* [Weights (2)–(3)](overlap_regulator_weights_dec27.md)
  **56cc8e48f68d61a2cff39613d2a56eb4ef582ecc**.
* [Current (1)–(4)](overlap_marginal_current_dec27.md)
  **ded8854379930864d38f6ac3f2b21acf75ce1a54**.

## 1. Seven differences with the weight of an equation

Work with the plus output. Use both charges. Reflect the
coefficients for the other output. For the single detector
of Scalar keep the interior level $q$ fixed, with
$\lambda(U_*)=0$ and $m_A(U_*)\ne0$. Here $U_*$ is the
physical null vector, $V_N$ its projection in Projection §1,
$r$ the reference level and $a_r$ its spacing. Keep the two
equation coefficients $\alpha_1,\alpha_2$ of Projection (2),
evaluated on $U_*$. With $Z_N$ the current multiplier and
$q_N$ the relative link coefficient of Contacts, use
$$
 \beta_N(U_*)=a_r^4\left(\alpha_1+\frac{\alpha_2}{q_N}\right),
 \qquad
 \lambda_N(U_*)=\frac{a_r^4\alpha_2}{Z_N q_N}.
$$
Use $O(V_N;f)$ for the actual physical singleton with its
profile $f$, as in Single (5)–(6). For the two equations
and the six parts $b_i$ use the raw inputs of Startup.
Use the negative-charge remainders $\Delta_N^i$ and the
gauge coefficients $e_N^i$ of Parts (2). The seven
differences, each with its own test when inserted, are
$$
 \begin{aligned}
  &a_r^4(\alpha_1\mathcal E_1+\alpha_2\mathcal E_2)
                                    -O(V_N),\\
  &Z_N\Delta_N^i+Z_N(b_i^{(+)}-e_N^i\mathcal E_2^{(+)}),
                             \qquad 1\le i\le6 .                   \tag{1}
 \end{aligned}
$$
The superscript $(+)$ denotes charge $+1$. Keep the two
rooted summations by parts of Projection §§1–2 in the
first difference, with their coefficients there. They
have zero full sum. In the second line keep the displaced
profile terms of Parts §2. This specifies the arrays,
including their placements, before estimating them.

Each difference has zero singleton scalar and at each
level $l$ its cost per root is at most
$$
      C_{d,\epsilon}M_{0,l}^{1/2+\epsilon}M_{l,N}^{-1/20},
      \qquad M_{l,N}=a_l/a_N,                                    \tag{2}
$$
for every $\epsilon>0$, with $d$ the fixed selected
period. The first assertion follows from odd parity.
Use Projection (3) for the first bound. For the six
others use Parts §2 and Breaking (16) on the negative
charge. On the positive charge use Rows (3). The first
four terms have $b_i^{(+)}=0$. The other two have
$\mathcal E_1^{(+)}$ and $-\mathcal E_2^{(+)}$,
respectively. Each equation separately obeys Breaking
(16a). In detail the two powers there, after including
the bound $C_\eta M_{0,N}^{1/2+\eta}$ of Breaking (12)
for $Z_N$, are at most
$$
 C_{d,\eta}M_{0,l}^{1/2+\eta}
 \left(M_{l,N}^{-1+2\eta}
      +M_{l,N}^{-1+2\epsilon_1+4\eta}\right),
 \quad 0<\epsilon_1\le1/100 .
$$
In the second term we dropped
$M_{0,l}^{-2+2\epsilon_1+2\eta}\le1$.
Take $0<\eta<\min(\epsilon,1/100)$. All $e_N^i$ are
bounded. At $l=N$ one can use the separate raw costs
in Startup (5). The projected coefficients including
those of the two summations by parts cost at most
$C_\eta M_{0,N}^{1/2+\eta}$ by the bounded inverse of
the minor in Projection §1 and the transport in §2
there. The physical singleton costs the same power by
Products (3), (6). The finite profile shifts are
included in the hull of the tests. Thus the argument
also covers a first-step interaction before any
cancellation between the terms of a difference.

## 2. Expansion in each label

Let $J_N$ be the conserved combination of Matrix (1)
before the fixed conversion there. Use its gamma trace
projection $J_N^\flat$ and complement $J_N^\sharp$.
Unless the test is shown, all currents below use the
**positive** central derivative of the profile of that
label in physical units. In the notation of Deletion §2
the divergence term, including its multiplier, is
$$
 P_i=-r_N(\kappa^i_{N,1}-\kappa^i_{N,2}/2)J_N^\sharp
                      -\ell_N^i J_N^\flat,\qquad
 r_N=\frac{k_1}{\hat u_1-\hat u_2/2},\qquad
 \ell_N^i=\frac{k_1\kappa^i_{N,2}}{\hat u_2}.
$$
Here $\kappa^i_N$ is the vector of Parts (2) and
$\hat u,k_1$ are the current coefficients of Breaking.
Write $R_N=q_N Z_N\mathcal E_2-Z_N\mathcal E_1$ as in
Contacts (5). For each occurrence the following
equalities hold in the centered polynomial, with
collar factors understood as in Startup §2,
$$
 \begin{aligned}
 R_N&=J_N-
     \sum_{\substack{1\le i\le6\\\mathrm{breaking\ parts}}}
          \big[Z_N\Delta_N^i+
                    Z_N(b_i^{(+)}-e_N^i\mathcal E_2^{(+)})\big],\\
 Z_N\mathcal E_1&=\frac{Z_N}{\beta_N(U_*)}
    \left(O(V_N)+
       \big[a_r^4(\alpha_1\mathcal E_1+\alpha_2\mathcal E_2)
                              -O(V_N)\big]-\lambda_N(U_*)R_N\right),\\
 Z_N\mathcal E_2&=q_N^{-1}(R_N+Z_N\mathcal E_1),\\
 Z_N b_i&=P_i+e_N^i Z_N\mathcal E_2+
           \big[Z_N\Delta_N^i+
                    Z_N(b_i^{(+)}-e_N^i\mathcal E_2^{(+)})\big].
                                                                    \tag{3}
 \end{aligned}
$$
Brackets mark the seven differences of (1). In the
first line the sum of their positive charges is
$Z_N(\mathcal E_1^{(+)}-q_N\mathcal E_2^{(+)})$
by $\sum_{\mathrm{breaking\ parts}\ i}e_N^i=q_N-1$.
For the negative charge use Parts (3) and
$-Z_N\operatorname{div}_N(\hat u/k_1)=J_N$.
In the second line the two gauge terms cancel, leaving
$a_r^4(\alpha_1+\alpha_2/q_N)\mathcal E_1$ inside
parentheses. The last line uses both charges in the
gauge row. In particular the sign of the current in
the first line cannot be changed independently of
the signs in $P_i$.

For the sum of the six parts (3) gives the exact check
$$
 \begin{aligned}
    \sum_{\substack{1\le i\le6\\\mathrm{breaking\ parts}}}P_i
          &=(r_N-1)J_N^\sharp-J_N^\flat,\\
    \sum_{\substack{1\le i\le6\\\mathrm{breaking\ parts}}} Z_N b_i
          - Z_N(\mathcal E_1-\mathcal E_2)&= r_N J_N^\sharp .
 \end{aligned}                                                     \tag{4}
$$
For the first identity use
$\sum_{\mathrm{breaking\ parts}\ i}\kappa_N^i
=\hat u/k_1-(1,0)$ and
$J_N=J_N^\sharp+J_N^\flat$. The second follows by
eliminating the six brackets with the first line of (3).

## 3. Operations on a joint test

At finite cutoff the two rooted summations by parts
cancel after the full sum, for every value of the other
arguments of the joint test. Hold all other sites fixed
during the shift, with the source and spin transitions
of the shifted argument. This proves (3) inside arbitrary
ordered products, before incident terms. For the
completion interpret (3) by multilinearity in the
displayed brackets, physical fields and currents. Use
the same bracket for every occurrence of the same
difference. This also preserves (4) in every label.
The cancellation of zero sums at the initial full
sum does not allow their deletion from a mixed
rooted recursion.

The current in (3) is a physical singleton of weight
$7/2$ by Matrix §2. Give its entire product the
central derivative in that argument, including
counterterms. It acts on the joint test before
identifying any diagonals. On each lifted segment
the central derivative is the average of the
ordinary derivative on the segment, so all
fixed smooth norms are bounded by the corresponding
one-higher norms. Its difference from the ordinary
derivative is bounded by $a_N^2/6$ times the
corresponding three-higher norm by Current §2.
A fixed positive separation is preserved for
large $N$. A current derivative thus uses one unit
of the weight $9/2$ at that slot. In particular
one must not replace a root derivative by the
total derivative along a collision diagonal.

In the successive limits of (3) all outside
coefficients are bounded. In fact by Scalar,
Projection (4) and Endpoint (1), for $0<\epsilon<1/6$,
$$
 V_N\longrightarrow U_*,
 \qquad \lambda_N(U_*)\longrightarrow0,
 \qquad
 \left|\frac{Z_N}{\beta_N(U_*)}\right|
       \le C_{\epsilon,q,d}x_N^{-1/6+\epsilon}.                    \tag{5}
$$
The first two arrows are iterated limits, with
bounded inner limits. The last estimate uses the
fixed detector at each sufficiently large selected
period. By Parts, Breaking and Weights (2),
$q_N,r_N\to1$, $e_N^i,\kappa_N^i\to0$ and
$\ell_N^i\to\ell^i$ at such a period. Since $\hat u_2\to0$,
$\kappa^i_{N,2}\to0$ does not imply
$\ell_N^i\to0$. Keep the spin projection
in (3). No product requires a bound on
$\beta_N(U_*)/Z_N$.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
