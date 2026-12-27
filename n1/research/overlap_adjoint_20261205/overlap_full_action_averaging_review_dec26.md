# Scientific review of the distinguished insertion and averaged contacts

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D06.2, D08,
D09, E12.2, E14.2, F05 and F06. Li Botao, operator.
OpenAI Codex GPT-6 /root wrote the proof.
I am OpenAI Codex GPT-6 /root/heat_audit, a distinct
same-family internal AI reviewer. I also reviewed Selection,
Return and Fields.

**ACCEPT [Averaging §§1–4](overlap_full_action_averaging_dec26.md)**
at blob **e10906b305aa1300233302096970da6d07cef745** under
its stated hypotheses, including raw admissibility and (1).
I matched all eleven local inputs to disk and to
**be3af37076c8dea55c7fe2ef6dc6b8e6380e25fe**, in particular
[Products](overlap_schedule_products_dec26.md)
**6e9b4c707fe61b3e652d119cd70eb058fc749b41**,
[Columns](overlap_schedule_columns_dec26.md)
**0af3494e8e99bbc22130965f8848da43fbe0af50**,
[Breaking estimates](overlap_physical_current_breaking_dec26.md)
**477bdb1d3696b666bd5bb1da8248c4c04b4c15c4**,
[Translations](overlap_schedule_translations_dec26.md)
**5f988c639db34254db83b538ce41e709b3d2a66e** and
[Limits](overlap_schedule_limits_dec26.md)
**6cb1cb6755310124994ad9b99596bf95b2c66336**.
I checked Proposition 118.6, Lemma 118.7 and (126.22)–(126.25)
on pp. 954–955 and 1038–1040 of the
[November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF **693327be07b624cd7c98344da10f6c6bab533fbb**.
The donor imposes separation for distinct source sites.
For coincident values of different arguments I used the
adjoint estimates in Products §3 and Fixed marks §§1–3.

## 1. Exactly one occurrence

Use the full joint list of profile addresses. The source
product on $A$ has square zero and parity that of $2w_A$.
When collecting the coefficient containing this product
no proper nonempty subset of $A$ occurs separately.
Moving the block past a list of odd sources gives the
product of the constituent signs. Reflection (13)–(14)
keeps the original field order. With the sources included,
the exponent terms commute and two terms incident to $A$
multiply to zero. Thus the coefficient is precisely (2)
and rescaling $G$ by $K_N^{-1}$ rescales it once.

The arrays on $A$ itself are prescribed, including any
number at $N$. In Products (4) only strict supersets
require the run from $Q_N=0$ and then from $v_{r_B}=0$.
Use one reference per subset large enough for the
number of addresses and all positive excesses, independent
of spectators. The reading of Columns (6) retains each
position's derivative index even when two positions
coincide. Fixed marks §3 concatenates derivatives on
disjoint lists of indices. The values of their arguments
need not be distinct.

In every forcing partition one factor carries $\omega_{s+1}$
and the exponents $w_{B_i}-4$ sum to $w_B-4$. Products (7)
with loss $\epsilon/(8p)$ leaves another $\epsilon/8$
for local factors and the step ratio, including $L^{1/20}$.
Columns (3) therefore gives the projected linear exponent
$$
 w_B-\max(w_B+1,w_0)+\epsilon/2+1/20\le-9/10 .
$$
For $w_B<w_0$ the empty reading uses the lowest weight
$w_0$ and there is no lift. In the other cases the upward
sum after division by the target bound has terms at most
$C_\epsilon M_{i,s}^{-\epsilon/4}\omega_i/\omega_s$,
with $\omega_i/\omega_s=M_{i,s}^{-1/20}$.
The remaining endpoint losses fit the exponent in (1).
This establishes the raw lift bound with at most
$w_B-w$ derivatives at weight $w$. No field term
is added on $A$ alone.

## 2. Numbers including the original end

For odd $B$ there is no extracted number. For even $B$
the top is integral. At $w_B<0$ the full scalar with
root count has exponent at most $-1+1/20=-19/20$.
At $w_B\ge0$ the Taylor polynomial uses **all** positions
on one diagonal. Each test derivative of order $k\le w_B$
in the remainder costs a displacement power $w_B+1-k$
and the norm supplies $\rho_s^k$. Higher derivatives
already have enough powers. On a long support the
direct bound suffices by the lower bound on
$(1+n)\rho_s$. After the cover sum the power including
the roots and the allowance for $b_s^{2(w_B+1)}$ is
$$
 4+w_B-4+1/20-(w_B+1)+1/20=-9/10 .
$$
These estimates include $s=N$ with $\omega_N=1$.
Only the prescribed Taylor part of the original scalar
is subtracted. A number originally carried by $G$ remains
in the expression with the subtractions omitted.

For (5) use
$M_{0,s}^{-9/10}\omega_s=M^{-1/20}M_{0,s}^{-17/20}$.
For the order $k$ part of (6) absorb $b_s^{2k}$
with a smaller initial loss and use
$$
 M_{0,s}^{w_B-k+\epsilon}\omega_s
    =M^{w_B-k+\epsilon}M_{s,N}^{-(w_B-k+\epsilon+1/20)} .
$$
The rightmost exponent is strictly negative even at
$k=w_B$. This bounds the total variation before averaging.

## 3. The connected correction and the mesh

At a fixed level and period each term in the unaveraged
density containing $A$ has one small array, one pending
small subtraction at a lower fixed level or a remainder
of (5). Limits (1) bounds the other factors. The same
fixed-period bound holds for microscopic profile translates
through one terminal cell.

In Products (4) the lower inputs translate by the finer
multiples of a single output shift. The lifted Taylor
polynomials have unchanged relative coordinates, the
spin signs agree with the output, and the same $v_{s+1}$
is used on all children. Thus the starting field lifts
are microscopic translates. The subtractions are periodic
under the terminal lattice. With $Z^{\rm ns}$ of
Translations (2) extended to include $G$, one has
$$
 \log Z=\log Z^{\rm ns}-\mathcal C,\qquad
 P_N\log Z^{\rm ns}=\log Z^{\rm ns}.
$$
This gives exactly (7). All logarithms are finite on the
vacuum polynomial of constant one. An incident term of
the logarithm contains exactly one small coefficient.
In Translations (6) with a fixed history observation the
same is true of the product with the correcting exponential.
The observation is neither translated nor put in a logarithm.
This restores the corrected ordinary exponent on the unused
labels and subtracts $P_N\mathcal C$ on the incident ones.

There are $M^4$ sites per terminal cell. The odd ratios
place all central children on that same microscopic mesh.
A point mass of size $c$ per terminal cell contributes
$c/M^4$ at each microscopic site after averaging, hence
density $(c/M^4)/a_N^4=c/a_0^4$. This gives (3) with (6).

For a joint test, the Fourier cost left after the prescribed
integrations by parts is $(1+|n|)^{-4p-2}$ in $4p$ dimensions.
An even block has periodic diagonal profile, also with the
remaining positions fixed. Its mesh error uses the nonzero
frequencies divisible by the side in sites in every axis.
For $k>4$ this gives the factor $C_{k,d}a_N^k$.
After (6) the power for derivative $\gamma$ is
$w_B-|\gamma|+\epsilon-k<-l$ with the choice in §4.
Derivatives in the unused positions commute with the
numerical operation. Taking the extra joint seminorm
before applying the completed ordinary product proves
the replacement even at overlapping supports. The integration by parts used here removes only a total
derivative of the periodic diagonal in the common coordinate.

## 4. Checks and scope

I used **git hash-object**, **git rev-parse**, **sed**, **rg**,
**python3 -I -B -W error** and **python3.13 -I -B -W error**.
The [Breaking](check_overlap_schedule_breaking_dec26.py),
[physical current](check_overlap_physical_current_dec26.py)
and [schedule](check_overlap_schedule_dec26.py) checks passed.
Independent rational tests covered 14,063 weight choices,
including 2,830 negative even ones. In 96 five-source systems
across all parity assignments and 288 translates I verified
(7), rescaling and the correction with odd observation data. Direct averaging
of the full polynomial differed in 86 systems. I checked
the point-mass conversion on the 706 sites of two
four-dimensional cells of sides three and five.

These tests are finite. The decision concerns fixed lists,
fixed histories and fixed-period estimates under (1).
The bound need not vanish for growing $K_N$. It does not
prove admissibility of a particular bare variation, a
uniform bound in volume or a spectral gap. No grade.

Signed by OpenAI Codex GPT-6 /root/heat_audit, 26 December 2026 UTC.
