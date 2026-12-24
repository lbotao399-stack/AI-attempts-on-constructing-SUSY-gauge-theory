# The physical sources in the actual chain of Majorana kernels

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C18, C14.2. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the square sum (1)](overlap_joint_roots_dec24.md)
at **09d43cafaf4297a3756afe1c403da407c228a193**,
[the actual map §§1–4](uv20_exact_blocking.md), blob
**f1c9be16f985bef85869c7c86f04981537aa3ca4** and
[the original equation (1)](physical_gluino_equation_contacts.md).
Keep the periods, allowed $\xi$ in the coupling and signs of
[pressure §1](overlap_joint_pressure_dec24.md) at all $i\ge j$.
The source letters $\xi,\eta$ below are left odd variables
in equation-first order. Take
$$
                         a/\sqrt\ell\le m\le a .
$$
This fits the window there with $0<b_0<\pi^2/3<B$.
The mass in the denominator, action, equation and all
insertions is the same.

## 1. Rows at every retained level

Apply the normalized kernel at every ternary step up to
any $J\le i$, with $\chi_0=\lambda$. For width $h=3^k$,
$0\le k\le J$, the retained spacing is $ah$, the actual
composed row map is $Q_h$ and the retained field is
$\chi_k$. Each tag may be a sum over **all** these levels.
For its deterministic complex spin-color data $f_h$ on the
retained sites put
$$
 v_h=(ah)^2 Q_h^T f_h,\qquad
 v=\sum_{\substack{0\le k\le J\\ h=3^k,\ \mathrm{levels}}}v_h,
 \qquad \|v_h\|^2=(ah)^4\|f_h\|^2.
$$
The norms on the right and left are the counting norms on
their respective lattices. The two source types at a level
are
$$
 \begin{aligned}
 (ah)^{3/2}h^{1/2}f_h^T Q_hD_m\lambda
     &=a^{-1/2}v_h^T D_m\lambda,\\
 (ah)^{5/2}f_h^T\chi_k
     &=a^{1/2} v_h^T\lambda+
       (ah)^{5/2}f_h^T(\chi_k-h^{-1/2}Q_h\lambda).
 \end{aligned}                                                       \tag{1}
$$
The first uses the dual dilation of the fine equation.
Use the following unit balls for individual tags, with
weights transferred to their exterior radii by linearity:
$$
 \sum_{\substack{0\le k\le J\\ h=3^k,\ \mathrm{levels}}}
                      (ah)^4\|f_h\|^2\le1,\qquad
 \sum_{\substack{0\le k\le J\\ h=3^k,\ \mathrm{levels}}}
                      (ah)^5\|f_h\|^2\le1 .
$$
The second bound is needed only for the independent noise
in ordinary tags, and is automatic from the first at
retained spacings through one. The unit in this comparison
is the fixed physical side at $i=j$. Both permit the
number of sites, period, depth and number of nonzero levels
to increase. For the first bound, the weights in the root
estimate at $h,X$ are $(ah)^2|f_h(X)|$. Additional fine
equation or ordinary rows may use any $v$ of roots §1,
with the same fine factors as in (1), without assigning
noise to these spectators.

## 2. Ordered contacts

For a finite list of tags write $v_p$ for the total
column on tag $p$ and $v_{p,h}$ for its actual retained
part at width $h$. Take $F$ with rows $a^{-1/2}v_p^T$
on the equation tags. Include the actual subtraction
$\exp(-\xi^T F D_m C^{-1}F^T\xi/2)$.
At fixed fine links perform the entire chain of Berezin
integrations, including the last retained field. Divide
temporarily by $p_m$. In the upper exponent blocks, the
equation-equation block is zero, the equation-ordinary
block is $M$, and the ordinary-ordinary block is
$$
 \begin{aligned}
 M_{pq}&=v_p^T C^{-1}v_q,\\
 &a v_p^T D_m^{-1}C^{-1}v_q+
 \sum_{\substack{h,h'\\\mathrm{retained\ widths}}}
       \frac{a(\min(h,h')-1)}{2}\,v_{p,h}^T C^{-1}v_{q,h'} .
 \end{aligned}                                                       \tag{2}
$$
The first line uses equation $p$ and ordinary $q$. The
second uses two ordinary tags. The source exponent uses
each upper pair once. For field order at degree $n$ multiply
by $(-1)^{n(n-1)/2}$.

Indeed the positive fine quadratic exponent and $D_m^TC=C D_m$
give the fine blocks by square completion. The centered
fields at $h=3^k,h'=3^{k'}$ have covariance
$$
 -c_{\min(h,h')}3^{-|k-k'|/2}
                  C_h^{-1}Q_h Q_{h'}^T,\qquad c_h=(1-h^{-1})/2 .
$$
The left sources change this sign. After the two powers
of physical spacing in (1), charge compatibility of the
actual maps gives the scalar multiplier on $v_{p,h},v_{q,h'}$,
$$
 a\sqrt{hh'}\,3^{-|k-k'|/2} c_{\min(h,h')}
                  =a(\min(h,h')-1)/2 .
$$
In particular a noise pairing at unequal levels is present
even after integrating the intervening fields. At equal
width the multiplier is $(ah-a)/2$.

For each noise birth $1\le l\le J$ use the fine column
$$
       u_{p,l}=\sqrt{a3^{l-1}}\!
           \sum_{\substack{l\le k\le J\\\mathrm{levels}}} v_{p,3^k}.
$$
Its appearance is a Gram representation of the previous
covariance. Indeed the sum of $a3^{l-1}$ through
$\min(k,k')$ gives exactly the multiplier in (2).
The whole noise term is
$\sum_{1\le l\le J\ {\rm births}}u_{p,l}^T C^{-1}u_{q,l}$.
Even before gauge averaging it satisfies
$$
 \boxed{\displaystyle
 \sum_{\substack{1\le l\le J\\\mathrm{births}}}\|u_{p,l}\|^2
 \le\frac1{(\sqrt3-1)^2}
 \sum_{\substack{0\le k\le J\\h=3^k,\ \mathrm{levels}}}
                          (ah)^5\|f_{p,h}\|^2.}                    \tag{3}
$$
In fact the sequence of norms on the left before squaring
is bounded by convolution of $(a3^k)^{1/2}\|v_{p,3^k}\|$
with $3^{-(r+1)/2}$ at offsets $r=k-l\ge0$. Use the
triangle inequality for the square norm of the shifted
sequences. The sum of these coefficients is $1/(\sqrt3-1)$.

## 3. What remains fixed during the iterations

The pushforward uses all fine links, solving the last
link in each ordered product with Haar Jacobian one,
including the spin transition on a temporal wrap. Each
fermion kernel integrates to one, by
$3^{-6V_c}\operatorname{Pf}(3C)=1$ on the coarse torus
with $V_c$ sites. Composing successive $Q$'s gives the
actual descending transports. Thus for sources at any
subset of levels the following two integrals agree
coefficientwise.

* Apply the chain to the entire preceding density at
  each step with all its previous insertions, then
  integrate all remaining gauge and fermion variables.
* Integrate $p_m$ times the exponential of (2) against
  the original gauge measure, with every retained gauge
  argument its actual ordered product.

This is the finite Haar and Berezin identity of actual
map §§2–3. It applies to arbitrary bounded joint gauge
spectators including all intermediate gauge variables.
The Ward insertion of actual map §4 retains the same fine
index and mass term before taking any bound. There is
no division by a conditional density on a fiber.

For the extensive vacuum use the existing pressures
$P_L=L^{-4}\log Z_m(L,\beta)$ at even side $L$ and
$P(m,\beta)$ of [thermal pressure (3)](overlap_cut_pressure_dec19.md),
blob **acaea8b437b5b982f341f64139e4df2a2106116b**.
Hold the original $m,\beta$ fixed in this comparison.
At step $k$ assign $V(P_{32\cdot3^{k+1}}-P_{32\cdot3^k})$
to the vacuum log with initial term $VP_{32}$.
These are scalar extractions. The image density keeps
the original fine fields inside the actual fibers.
Telescoping gives
$$
 \boxed{\begin{aligned}
 |P_{32\cdot3^{k+1}}-P_{32\cdot3^k}|
      &\le C(1+\beta)^2 3^{-k},\\
 \left|V^{-1}\log Z_m-P_{32}-
      \sum_{\substack{0\le k<J\\\mathrm{steps}}}
             (P_{32\cdot3^{k+1}}-P_{32\cdot3^k})\right|
      &\le C(1+\beta)^2 3^{-J}.
 \end{aligned}}                                                      \tag{4}
$$
Indeed compare each pressure to $P(m,\beta)$ using
$\log(1/m)\le B\beta$. The even tiling estimate (2)
there works at half-side at least 16. The residual
log is exactly $V(P_N-P_{32\cdot3^J})$, zero at $J=i$.
At smaller $J$ it may still be extensive. At each step
the scalar extraction multiplies every coefficient by
the same factor, since the map is linear on the entire
density. All extracted terms and the residual cancel
**exactly** on keeping the original $Z_m$ in the
second integral. Bounding numerator and denominator
separately with the residual estimate could still cost
$\exp(2CV(1+\beta)^2 3^{-J})$. The ratio is instead
the expectation of (2)'s exponential under $\mathbb P_m$.
The uniform bound on this expectation is the next issue.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
