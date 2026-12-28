# A rational enclosure of the opposite-chirality cubic Ward contact

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2, E08.2, E10.2, E12.2, E15.2, E16.2 and D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input main **44a194c3dfda82840e7c292453ee74150a4e52f6**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center and zero angle. Keep the positive exponent,
fixed orientation, all saturations and original single denominator.
Use the hypotheses of the cited adjoint estimates, including those of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

The integral in this note is a free symbol calculation. The use of that integral for the fluctuating law is a separate step.

* [Rows](overlap_complete_breaking_dec26.md)
  **5a929d45142dc5b2042a37236fb186f63c0bc7cb**.
* [Bare](ward20_current_and_defect.md)
  **b329e53892664337843c780a5750c964309e57af**.
* [Super](overlap_supercurrent_separated_dec25.md)
  **c7243f773b7215c5e43a3654569860108ad099b8**.
* [Table](overlap_joint_schedule_table_dec26.md)
  **e740066ac9bbe1c41b68ec70286c9397fefc5486**.

Use the projection and axis order of the following comparisons on PR #1070. In particular the sign below refers to the **stripped** real component of §5 of the hypercubic scalar. The original ordered extraction and the physical multiplier are left in place.

* [three-derivative test](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5d06dd7e63258df4cd525021572390098ae1f384/n1/research/overlap_adjoint_20261205/map134_scoped_research_snapshot_dec27/E07-2-opposite-spin32-individual-six-row-cubic-contact-ledger-dec27.md)
  **8cb2b3e6ed0e6fd5915f358d1d12ce027fd46930**.
* [hypercubic scalar](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5d06dd7e63258df4cd525021572390098ae1f384/n1/research/overlap_adjoint_20261205/map134_scoped_research_snapshot_dec27/E07-2-opposite-chirality-spinthreehalf-local-contact-hypercubic-cubic-jet-dec27.md)
  **ed5a138d74a6fe4ba1cecafc906d202a8a8b48de**.
* [nearest-neighbor support](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5d06dd7e63258df4cd525021572390098ae1f384/n1/research/overlap_adjoint_20261205/map134_scoped_research_snapshot_dec27/E07-2-opposite-spin32-individual-six-row-exact-nearest-support-audit-947local-dec27.md)
  **88ce749c3215f7806238ad0ead4f7d909cc9b69f**.

Author calculations in this proposal are reproducible with

* [exact algebra and error](check_overlap_ward_cubic_proof_dec28.py)
  **b4752df9a9dbb1f65f3d80725a5c5d0378d64adf**,
* [integer midpoint rule](check_overlap_ward_cubic_integral_dec28.cpp)
  **fc6506a7cfc87af7613db6f6f606860c172da643**.

## 1. The projected integral

Use physical axes $1,2,3,4$ in the spin identification.
With $\sigma_j$ equal to $-\mathrm i$ times the $j$th
Pauli matrix and $\sigma_4=1$, take $\eta_j^+$ for the
real matrix of left multiplication by $-\sigma_j$,
and $\eta_j^-$ for minus the matrix of right
multiplication by $\sigma_j$. Thus for spatial cyclic
$(j,k,l)$ the independent entries are
$(\eta^\pm_j)_{4j}=1$ and $(\eta^\pm_j)_{kl}=\pm1$,
with the opposite transposes. The embedding of a vector
in vector times opposite two-form has blocks $\eta_j^-$.
Its transpose times itself is $3$ times the identity.
Thus the $(1,3)$ component left after removing the
vector is $(2A_{13}+A_{31}+A_{42})/3$ for input $A$.

Use momentum $p$ on the four-torus with product measure
$dp/(2\pi)^4$. Put $s_i=\sin p_i$, $q_i=\cos p_i$,
$a_i=1-q_i$, $h_i=(1+q_i)/2$ and $u_i=s_i^2$.
The Wilson denominator and the square of the overlap
denominator are
$$
 X=2\sum_{\substack{i=1,\ldots,4\\\mathrm{axes}}}a_i,
 \qquad W=1+2\sum_{\substack{1\le i<j\le4\\\mathrm{axis\ pairs}}}a_i a_j .
$$
For the clover, the coefficient of link direction
$\lambda$ in the linear curl has $\mathrm i s_n\cos(p_\lambda/2)$
in the $(n,\lambda)$ component. The gradient drops out
by $2\sin(p_\lambda/2)\cos(p_\lambda/2)=s_\lambda$.
The one-color cross covariance in the above coordinates
is therefore
$$
 C_{ji}=X^{-1}(\eta_j^{+T}s)^T\operatorname{diag}(h)
                                  (\eta_i^{-T}s).
$$
In the off-diagonal block of the flat overlap,
the factor $2$ of Super (9) cancels $1/2$.
For the $112$ relative moment the derivative
on this block acts on $s W^{-1/2}$.
The vector of derivatives and the three columns are
$$
 \begin{aligned}
  d&=\partial_{p_1}^2\partial_{p_2}(s W^{-1/2}),\\
  A&=\int(\eta_1^+d,\eta_2^+d,\eta_3^+d)\, C\,\frac{dp}{(2\pi)^4}.
 \end{aligned}
$$
All derivatives are away from the Wilson factor.
We obtain
$$
 \boxed{\displaystyle
 \frac{1616204}{10^9}
 <\frac{2A_{13}+A_{31}+A_{42}}3
 <\frac{1616219}{10^9}.}                                          \tag{1}
$$

For the rest of the calculation number the same four
axes $0,1,2,3$ as in the parity reduction of §5 of the
comparison. Write $B_i=X/2-a_i$. Directly
$\partial_{p_i}W=2s_i B_i$,
$\partial_{p_i}B_i=0$ and
$\partial_{p_j}B_i=s_j$ for $j\ne i$. Hence
$$
 \begin{aligned}
 R&=-15u_0B_0^2 B_1+3Wq_0 B_0 B_1+6Wu_0 B_0-W^2q_0,\\
 T_0&=R+2q_0 W(3 B_0 B_1-W)+W^2 B_1,\\
 T_1&=u_1R+q_1 W(3u_0 B_0^2-Wq_0 B_0),\\
 W^{7/2}d&=(s_0s_1 T_0,T_1,s_2s_1R,s_3s_1R)^T.
 \end{aligned}
$$
In $C$ keep the two equal sine indices against $T_1$
and just the two orders of $(l,1)$ against $s_l s_1$
for $l\ne1$. All other terms are odd in some momentum.
For $P$ of the comparison the remaining numerator is
$$
 \begin{aligned}
 XP={}&2(h_2u_3+h_3u_2-h_0u_1-h_1u_0)\\
      &+(h_1-h_0)(u_2+u_3)+(h_2+h_3)(u_1-u_0),\\
 3 X W^{7/2}\,(\text{even integrand})
    ={}&2(h_2+h_3)u_0u_1 T_0\\
       &-((h_0+h_3)u_2+(h_0+h_2)u_3)u_1R+(XP)T_1 .
 \end{aligned}                                                     \tag{2}
$$
The algebra check obtains both real actions from the
Pauli traces, performs the rank-eight projection on
the entire tensor, then the even extraction. It
also differentiates in order $1,0,0$ independently
of the three displayed polynomials.

## 2. The origin and the polynomial comparison

Both the integral and the midpoint rule below are
unchanged by averaging (2) over the $24$ permutations.
The absolute value of the averaged numerator on the
right of (2) is bounded on $[0,2]^4$ by
$$
                          \tfrac12 X^2 W^3 .                        \tag{3}
$$
Here are finite instructions for verifying the inequality.
Use $u_i=a_i(2-a_i)$ and substitute $a_i=2z_i/(1+z_i)$.
Clear $(1+z_i)^6$ in each variable, since every degree
in a single variable is at most six. In coordinate $i$
a coefficient at exponent $j$ contributes to exponent
$m\ge j$ with multiplier $2^j\binom{6-j}{m-j}$.
Apply this rule successively on all four coordinates
to the unsymmetrized right side of (2) and to
$X^2W^3/2$. For every exponent vector in
$\{0,\ldots,6\}^4$ the absolute sum of the $24$
permutations of the first coefficient is bounded by
$24$ times the second coefficient. The exact check
`positive_box` gives $2401$ comparisons, including
$10$ equalities with strictly positive right side.
All monomials in $z$ are nonnegative. Continuity
gives the upper faces of the box. In particular the
averaged integrand is bounded by $X/6$ since $W\ge1$.
No separate value of $u_i/X$ at the origin is needed.

To cancel the pole by a polynomial of controlled
degree, use $\cos\theta=1-X/8$ and the fourth power
of the normalized Fejér kernel
$$
 \left(\frac{1-\cos(32\theta)}{32^2(1-\cos\theta)}\right)^4
 =\left(\frac{\sin(16\theta)}{32\sin(\theta/2)}\right)^8 .
                                                                    \tag{4}
$$
Its degree in $X$ is $124$, its value at zero is one,
and its values are in $[0,1]$ by the geometric sum.
Replace $1/X$ by $(1-(4))/X$, a polynomial of degree
$123$. For either average the cost is at most
one sixth the mean of $X$ times (4). That mean is
strictly below $16/10^9$. To reproduce this rational
inequality, start at $1-2x$ with $x=X/16$ and double
the angle five times by squaring, multiplying by two
and subtracting one. Subtract the result from one,
divide by $2\cdot32^2 x$ and take the fourth power.
Multiply by $X$ and use
$$
 \int_{-\pi}^{\pi} (2-2\cos p)^k\,\frac{dp}{2\pi}
           =\binom{2k}{k}.
$$
Indeed the constant term of $(1-e^{\mathrm i p})^k
(1-e^{-\mathrm i p})^k$ is this binomial coefficient.
Combine two independent sums by binomial expansion.
This is `moment` and `bounds` of the algebra check.

For $1\le W\le49$ use $W=25+24\cos\theta$ in this
next comparison only. Thus
$W=16|1+3e^{\mathrm i\theta}/4|^2$. Expand
$(1+3e^{\mathrm i\theta}/4)^{-7/2}$ through degree
$126$. Its modulus squared times $16^{-7/2}$ is a
polynomial in $W$ of degree at most $126$, since
the frequencies are **differences** of two integers
from $0$ through $126$. The absolute ratios of the
successive series terms are $3(2k+5)/(8k)$ for the
step from $k-1$ to $k$. They decrease. The relative
tail of the complex series is bounded by
$$
 \frac{8}{1-3(2\cdot128+5)/(8\cdot128)}
 \prod_{\substack{1\le k\le127\\\mathrm{series\ steps}}}
                            \frac{3(2k+5)}{8k},
$$
because $(7/4)^{7/2}<8$. Multiplying this bound by
two plus itself gives a relative error below
$53/10^{11}$ for the modulus squared. The factor
one minus (4) is in $[0,1]$. The cost of this second
change is at most $(8/6)\,53/10^{11}$ since the mean
of $X$ is eight.

The midpoint rule uses $128$ equal cells on $[0,\pi]$
per axis and weight $128^{-4}$ per point. It is exact
through degree $255$ in each cosine. Indeed the
doubling by reflection gives the $256$ equally
spaced shifted points on the circle, whose nonconstant
frequencies of absolute value below $256$ sum to zero.
This applies to $X$ times (4) and to the comparison
integrand, since
$$
              6+123+126=255.
$$
Use the two comparison costs for both averages.
The absolute difference between the desired integral
and the actual midpoint rule is strictly less than
$$
             \frac{2}{6}
            \left(\frac{16}{10^9}+
                  \frac{8\cdot53}{10^{11}}\right)
                          <\frac7{10^9}.                            \tag{5}
$$

## 3. Integer evaluation

Compute the cosines from zero by seven applications
of the positive half-angle square root and reflection.
All enclosing endpoints in `orbit` are integers
times $2^{-44}$. Addition and subtraction use the
respective endpoint pairs. For multiplication use
the extreme endpoint products and round outwards,
for division use the sign at each numerator end
and the ordered strictly positive denominator.
Each square root is bracketed by consecutive integers
after scaling its argument by $2^{88}$. Check both
squares. Signed right shifts use the C++20 floor
rule. The signed integer overflow and undefined
behavior checks remained enabled in the run.

Sum over weakly increasing quadruples. The two last
axes of (2) are interchangeable, hence sum over
the twelve ordered choices of the first two axes
and divide by twelve. Give each quadruple the
number $24$ divided by the product of factorials
of its equal-index run lengths. This includes
the cases of repeated coordinates. The final
integer division rounds outwards in units $10^{-9}$.
The exact output was

```text
orbits 11716640, points 268435456, midpoint interval [1616211,1616212]/1000000000
```

Together with (5) this proves (1). The commands were

```sh
python3 -I -B check_overlap_ward_cubic_proof_dec28.py
clang++ -Wall -Wextra -Werror -O3 -std=c++20 -ftrapv -fsanitize=undefined -fno-sanitize-recover=all check_overlap_ward_cubic_integral_dec28.cpp -o "$w/physical-tests/cubic"
"$w/physical-tests/cubic"
```

Here `python3` used SymPy 1.14 and `$w`
was the local work directory. These calculations
evaluate the projected Fourier integral. Its
nonzero value survives an invertible spinor
identification and a nonzero extraction phase.
Equation (1) assigns no sign to a different
polarization of the physical field.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
