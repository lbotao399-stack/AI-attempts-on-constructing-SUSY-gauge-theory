# Where the joint Legendre interactions occur

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint_overlap B08.5, C14.2 and C18.
Operator Li Botao. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the Legendre theorem](overlap_connected_legendre_dec24.md)
at **09436679374db7b07d8428c6a139f8002da8555b** and the
[compatible frames of the chain](overlap_connected_chain_dec24.md).
We isolate the full nonlinear part and specify the output
norms at arbitrarily large physical spacings.

## 1. Consecutive selected levels

Order the selected widths $h_0<h_1<\cdots<h_q$ and put
$d_j=h_j/h_{j-1}$ for $j\ge1$. The intervening framed mean is
$$
           U_j=O_{h_j} Q_{h_j} Q_{h_{j-1}}^T O_{h_{j-1}}^T .
$$
These are deterministic charge coisometries by chain §1.
For a column $z$ of fields define the triangular transformation
$$
      (Fz)_0=z_0,\qquad (Fz)_j=z_j-d_j^{-1/2}U_j z_{j-1}.
$$
Use $\zeta=F^{-T}\eta$. This operation is in the source and
field arguments only. At fixed fine links the transformed
fields after the first are the sums of the independent
noise births in the disjoint intervening intervals, transported
to their end levels. The original kernel composition gives
each its own left-source matrix $c_{d_j} C^{-1}$. Indeed a
single step has scalar $1/3$, so $l$ steps use the sum of
$3^{-s}$ over birth offsets $1\le s\le l$, equal to
$(1-3^{-l})/2$. The remaining first field is unchanged.
This works also when there is just one level, with no
intervening terms.

In the gauge integral use the same first frame $O_{h_0}$
even if formed with gauge links at levels above it.
With subscript $0$ on a functional here indicating the
first **selected level**, the full identities are
$$
 \begin{aligned}
       F S F^T&=\operatorname{diag}(s_{h_0}1,
                                     c_{d_1}1,\ldots,c_{d_q}1),\\
 W_b(\eta)&=W_{b,0}(\zeta_0)+
       \tfrac12\sum_{\substack{1\le j\le q\\\mathrm{intervals}}}
                         c_{d_j}\zeta_j^TC^{-1}\zeta_j,\\
 \Gamma_b(\varphi)&=\Gamma_{b,0}(\varphi_0)+
       \tfrac12\sum_{\substack{1\le j\le q\\\mathrm{intervals}}}
                      c_{d_j}^{-1}(F\varphi)_j^T C(F\varphi)_j .
 \end{aligned}                                                       \tag{1}
$$
For the first equality the microscopic lift cancels on
all later differences. For the second equality the centered
noise factors are independent of the gauge field, so they
factor **before** taking the logarithm. The dual relation
$\eta^T\varphi=\zeta^TF\varphi$ gives
$F\varphi=\partial^L_\zeta W_b(F^T\zeta)$ and proves the last
identity by the positive Legendre convention. It applies
whenever the first source map has an inverse and the source
body is nonzero, with both supplied on the positive domain
of the Legendre theorem for large cutoff index.

The factorization of the source polynomial before division
also holds at zero mass, by the normalized kernel identities
on the undivided polynomial. In particular a nonzero
four-row coefficient from a vacuum-null component travels
with the first field. No inverse on that component enters
(1). The separation concerns simultaneous observations of
the actual nested fields in the prescribed frames. A
Wilsonian action obtained by integrating out the first
field need not be quadratic at the next width.

## 2. Outputs in physical units

The same formulas hold for the contact vertex with first
term $\varphi_0^T C\varphi_0/(2s_{h_0})$. Hence
$$
 \begin{aligned}
 \Gamma_b-\Gamma_*&=(\Gamma_{b,0}-\Gamma_{*,0})(\varphi_0),\\
 (\eta_b-\eta_*)_j&=
  \begin{cases}
  (\eta_{b,0}-\eta_{*,0})(\varphi_0),&j=0,\\
  0,&j>0 .
  \end{cases}                                                       \tag{2}
 \end{aligned}
$$
In particular the noncontact part of the gradient in the
physical argument $y_j=(ah_j)^{1/2}\varphi_j$ is controlled
in the full direct sum, by differentiating the scalar estimate
after the substitution in Legendre §2. The raw column estimate
of Legendre §3 after this input substitution by itself would
not justify multiplying an arbitrary output by the unbounded
factors $\sqrt{ah_j}$.

For the quarter turn of Legendre (2), put
$z=\varphi'-R_5\varphi$. Since $F$ commutes with the spin
action and the later quadratic factors give the exact
rotation $R_5$ of their field arguments, $(Fz)_j=0$ for
$j\ge1$. Thus
$$
            z_j=\sqrt{h_0/h_j}\ U_j\cdots U_1 z_0 .
$$
The leading output $z_0$ is bounded by the source estimate
on the first level. More explicitly its norm at an input
radius $R\max(1,(ah_0)^{-1/2})$ is at most
$$
      C_{R,M,\alpha}\left(h_0^{-1}
                   +\ell^{1/4}\beta^{-\epsilon/32}T^3\right)
                   e^{C_{R,M,\alpha} A_*\sqrt T}                    \tag{3}
$$
by analytic (5), its reciprocal and derivative estimates,
and the contraction in Legendre §1, without absorbing the
prefactors there. Use the same formula for the first-level
substitution. If $ah_0\ge1$, at physical radius $R$ improve
(3) by $(ah_0)^{-1/2}$ because every term of $z_0$ has
positive degree. For $ah_0<1$ the output factor
$\sqrt{ah_0}$ is at most one. Consequently for the physical
input column $y$ the output difference with components
$\sqrt{ah_j}z_j$ has norm at most
$C_{R,M,\alpha}\beta^{-\epsilon/64}$ in analytic (2)
using the **maximum of the level counting norms** for the
output and the square sum for the input. This follows
coefficientwise from the contraction of every $U_j$.
No joint square sum of these rescaled output errors over
unboundedly many levels is inferred from (3).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
