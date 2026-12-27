# Scientific review of the Legendre response for two microscopic marks

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E13.2 with E07.2 and
E12.2 inputs. Li Botao, operator. OpenAI Codex GPT-6 /root wrote
the proof. I am OpenAI Codex GPT-6 /root/heat_audit, a distinct
same-family internal AI reviewer. I also reviewed Source and Exchange.

**ACCEPT [Legendre §§1–3](overlap_coincident_marks_legendre_dec26.md)**
at blob **7d81af69a0cf64755edfd1d10f6c5cbc408ddd6c** under its stated
hypotheses. All nine inputs match
**1df7bfd4313757320f3749b291692299042089d5**. Eight agree with
**3cd1e70857059c08f0d5b1acd38c6cfa0446986a**. The new one is
[Source (1)–(6)](overlap_coincident_marks_source_dec26.md)
**4a7b02bd999b354ad9bae84ba4b2abece8858b4b**.
The [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF **693327be07b624cd7c98344da10f6c6bab533fbb**, enters through
the shared substitutions on pp. 954–955 used in Source.

## 1. Source order and the fixed field

With $U_0,U_i,U_{12}$ as in Legendre §2, the square of the sum of
the singleton terms is $-2\tau_1\tau_2 U_1 U_2$. Hence the coefficient
in the logarithm is
$$
 \frac{U_{12}}{U_0}+\frac{U_1 U_2}{U_0^2}.
$$
The common noise exponential has no marks and cancels in these
ratios. The field expression for $U_{12}$ already uses
$-O_1O_2+O'_{12}-w_{12}=-\mathsf T_N(12)$, with the clover term
negative in $O'_{12}$ by [Marked (6)–(7)](overlap_marked_identity_dec26.md)
**42e7bd87deb31f5a72dc61563e70c0e81b69614a**.

For the source Jacobian $H=\partial^L_\eta\varphi$ of
[Exchange (5)](overlap_microscopic_marks_exchange_dec26.md)
**99fcd470bc5b7c7757f1745d07e88af527def71b**, differentiating
$\varphi$ at fixed classical field gives at zero marks
$$
 H\,\partial^L_{\tau_2}\eta
 =-\partial^L_{\tau_2}\partial^L_\eta W
 =\partial^L_\eta\partial^L_{\tau_2}W
 =\partial^L_\eta(U_2/U_0).
$$
The inverse-source derivative in the first derivative cancels
against that of $\eta^T\varphi$. The second derivative therefore
adds $(\partial^L_\eta(U_1/U_0))^TH^{-1}\partial^L_\eta(U_2/U_0)$
with a plus sign, in the order of
[Two-current (10)–(12)](double_current_legendre_contacts_dec08.md)
**b7e0a3ef6ad909ba5007fa9b676501a9a087f98a**.
The scalar logarithm distinguishing $\mathcal K$ from $\Gamma$
can affect only degree zero. There the product of singletons
vanishes and the exchange obeys Exchange (8).

## 2. Degree count and the converse

The scalar $z(g)$ and its reciprocal are bounded on the fixed gauge
box by positivity and boundedness of the tilt. At degree two
$$
 [U_{12}/U_0]_2=z^{-1}[U_{12}]_2-z^{-2}[U_{12}]_0[U_0]_2.
$$
The second term costs $a^{1-\epsilon}$. The first has leading
part $z^{-1}D(g;\eta)$ with no additional alternating factor.
At positive even source degree $j$ the exponents before losses
are $j/2-1$ for the pair ratio, $j/2$ for that ratio with equal
current chiralities, $j/2+2$ for the singleton product and
$j/2+3$ for the exchange.

For the substituted degrees $l_i$ of total $k$, the sum of the
inverse-source exponents before losses is
$$
 \sum_{\substack{i\\\mathrm{nonlinear\ slots}}}\frac{l_i+1}{2}
   =\frac{k-j}{2}
        +\#\{\mathrm{nonlinear\ slots}\}.
$$
Thus no lower degree worsens the asserted bounds. At degree two
the substitution is purely linear. By
[Amputation (7)–(9)](full_source_legendre_axial_dec07.md)
**6bf054b919411cb4bde43e428df8ca2a752c26c7** the inverse body is
$CG_b^{-1}$ of norm at most $2b/(b+1)$. Its difference from $2C$
costs $a^{1-\epsilon/2}$ by the inverse identity and Exchange §3.
Using $a^{-\epsilon/2}$ for $D$ gives the stated quadratic error.
Conversely,
$$
 D(g;\eta)=z(g)[F]_2\big(g,(2C)^{-1}\eta\big)
                             +O_\epsilon(a^{1-\epsilon}).
$$
The same conclusion for derivatives uses all lower orders through
the product rule. This equivalence is for the tilted entries in
(1) at the specified tests, fixed period, level and one noisy width.
It implies no variation limit for an untested measure from one
fixed list of gauge tests.

## 3. Index and finite checks

The empty output in [Chain (2)–(3)](overlap_occupied_chain_dec24.md)
**c9c0d637e7553f0a75746d932f12cff6a0d4211e** evaluates the
microscopic centered word itself. For opposite current chiralities,
[Insertions §2](overlap_division_insertions_dec24.md)
**580320f6fd4bbbce6466c0472710532b7ed59b82** permits only the
neutral bilinear and a scalar in addition to the two rows.
Each term thus has equal plus and minus counts before the last
two coordinates. Their possible differences are $2,0,-2$.
By [Words (5)](overlap_occupied_words_dec24.md)
**72170af7001bbbb355ebe1409d7f09eb4df5b1f1** the difference must
equal the actual index, a multiple of four in this background.
Only zero survives, with $2\cdot2=4$ mixed entries. Both $C$ and
the transport preserve the splitting. This count is confined to
(1). It does not assume invertibility on index zero or restrict
the original unprojected polynomial to that sector.

I used **git hash-object**, **git rev-parse**, **sed**, **rg** and
**python3 -I -B -W error**. The [two-current](check_double_current_legendre_contacts_dec08.py)
suite passed 804 assertions, [amputation](check_full_source_legendre_axial_dec07.py)
passed four fixtures and [microscopic](check_overlap_microscopic_marks_dec26.py)
passed eleven tests. I independently inverted the marked mean map
in the exterior algebra of four ordinary variables and two marks
over the rationals. All 60 nonlinear examples agreed with (4)
and the quadratic division formula. Reversing the pair sign failed
in 60, reversing the singleton product sign in 53 and reversing
the exchange sign in 53. All had nonzero quadratic and quartic
responses. The minimum exponent over ordered substitutions agreed
in 600 degree and chirality cases through degree 48. These are
finite algebra checks. Decay of the opposite-chirality entries
in (1) is still required to conclude vanishing. This review
makes no grade or spectral claim.

Signed by OpenAI Codex GPT-6 /root/heat_audit, 26 December 2026 UTC.
