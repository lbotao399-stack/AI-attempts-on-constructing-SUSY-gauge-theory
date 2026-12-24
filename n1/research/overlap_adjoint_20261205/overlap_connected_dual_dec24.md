# Joint inversion with the corrected equation down to the fine grid

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint_overlap C14.2, C18 and E10.2.
Operator Li Botao. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the physical equation (1)–(2)](physical_gluino_equation_contacts.md),
blob **300320df98048a49fc8316a4abe5372381745765**,
and [analytic (2)–(5)](overlap_connected_analytic_dec24.md)
through **97d102af3a4e3c93fa6f4ba4997d68b5e4cd071c**.
This is the Legendre transform in **both** the corrected equation
and the ordinary sources. Amputation of ordinary fields alone
was treated [separately](overlap_connected_legendre_dec24.md).

## 1. Algebra including zero mass

Use one width $h=3^k$, $0\le k\le i$, including $Q_1=1$,
and the complete unframed fields. Use the physical site powers
of [chain (1)](overlap_joint_kernel_dec24.md), putting the two
profiles in counting coordinates $(ah)^2 f_h$. Thus the left
odd arguments $\xi,\eta$ in these coordinates couple in order to
$$
       a^{-1/2} Q_h D_m\lambda,\qquad
                          (ah)^{1/2}\chi_k .
$$
Multiply the integrand by the actual equation self-subtraction
$$
   \exp\left(-\frac1{2a}\xi^T Q_h D_m C^{-1} Q_h^T\xi\right).
$$
Hold $0\le m\le1$ and use the original gauge law and $b$ of
analytic §2. Let $W_{b,h}$ be the ordinary source logarithm,
normalized by the original tilted vacuum. The joint logarithm is
$$
            W(\xi,\eta)=\xi^TC^{-1}\eta+W_{b,h}(\eta).              \tag{1}
$$
For $m>0$ this follows by square completion. Before integration
and division the multiplicative identity is polynomial in $m$
and holds also at zero. The tilted denominator is nonzero by
the same strip estimate, since the original thermal free field
has a positive massless neighborhood. No division on a field
with a kernel is needed. Equation (1) is an identity after the
whole gauge integral. It holds also with the same rotations on
the two fields at each site and the corresponding actual rotated
self-subtraction, since the mixed charge remains deterministic.

In the left convention let $\psi,\varphi$ be the derivatives
with respect to $\xi,\eta$ respectively. Since $(C^{-1})^T=-C^{-1}$,
$$
 \begin{aligned}
     \psi&=C^{-1}\eta,&
     \varphi&=C^{-1}\xi+\partial^L W_{b,h}(\eta),\\
     \eta&=C\psi,&
     \xi&=C\big(\varphi-\partial^L W_{b,h}(C\psi)\big).
 \end{aligned}
$$
Here $\partial^L W_{b,h}(C\psi)$ means the derivative in its
own argument followed by substitution. The actual joint vertex is
$$
 \boxed{\displaystyle
 \Gamma(\psi,\varphi)=W_{b,h}(C\psi)-(C\psi)^T\varphi .}             \tag{2}
$$
Indeed $W-\xi^T\psi-\eta^T\varphi$ cancels the first summand
of (1). Differentiating (2) recovers the two inverse columns
with these signs. This inverse needs no estimate on the ordinary
two-point inverse. It exists even if the latter is singular.
It also retains the independent source saturation at zero mass.

## 2. Every width on a common positive window

Take $a/u\le m\le a$, $1\le u=o(\ell^2)$ and the tori of
[the target](overlap_connected_target_dec24.md). For each
fixed $R$, in norm (2) of analytic on the full counting space,
$$
 \boxed{\begin{aligned}
 W_{\rm n}(\eta)&=\tfrac12 ah\,c_h\,\eta^T C^{-1}\eta,\qquad
                                      c_h=(1-h^{-1})/2,\\
 |W_{b,h}-W_{\rm n}|_R
 &+\left|\Gamma-\left(W_{\rm n}(C\psi)-(C\psi)^T\varphi\right)
                                                   \right|_R
        \le C_{R,M,\alpha}\beta^{-\epsilon/64}.
 \end{aligned}}                                                       \tag{3}
$$
The same bound holds for the difference of the inverse maps
by differentiation at $R+1$, with any fixed mixed gauge
derivatives as in analytic §3. The known noise can grow with
$ah$ when the periods are unbounded. It has been kept exactly.
The result is uniform at each width with no lower bound on its
physical size. For arbitrary sitewise link-dependent frames as
in [terminal rows](overlap_connected_frames_dec24.md) use the
additional restriction $ah\ge\ell^{-1/2}$.

In fact remove just the deterministic noise exponential.
The entire remaining ordinary polynomial is the normalized
gauge mixture of exponentials with skew matrix
$$
                    A=a Q_h D_m^{-1} C^{-1} Q_h^T .
$$
It has $\|A\|\le u$. At any deterministic unit inputs $v,w$
the expected absolute pair is bounded by
$$
        \mathbb E_m|v^T A w|
           \le (a/m)\left(\mathbb E_m\|G C^{-1}Q_h^T w\|^2\right)^{1/2}
           \le C u\ell\,\beta^{-\epsilon/16}.
$$
Here $G=m D_m^{-1}$ and [coherent columns (1)](overlap_joint_roots_dec24.md)
apply to the prescribed data on this single level.
For the framed version insert the color rotations in both
rows, then terminal rows (1) gives instead
$C u\ell^{1/4}\beta^{-\epsilon/32}(1+(hm)^{-1})^2$.
In that case $(hm)^{-1}\le u\sqrt\ell$. These two bounds
allow arbitrary bounded joint gauge multipliers outside a
pair. With base skew matrix zero, the interpolation of
analytic (5) now costs at most
$$
 C_{R,M,\alpha}\left[\sup_{\|v\|,\|w\|\le1}
             \mathbb E_m |v^T A w|\right] e^{C R\sqrt u}
$$
for the difference of the noise-removed polynomial from one,
using the rotated matrix where applicable. This is at most
$C_{R,M,\alpha}\beta^{-\epsilon/64}$ since $\sqrt u=o(\ell)$.
For large cutoff index take its logarithm by the convergent
norm series. Restore $W_{\rm n}$ and use (2). This proves
(3) and all the indicated derivatives. This proof uses the
ordinary physical dilation on just one selected level at a
time, without reusing the positive-resolution raw inverse
bound in the ultraviolet.

## 3. What the four-row term measures at zero

For four ordinary test directions write $H_2,H_4$ for the
degree-two and four parts of the normalized ordinary polynomial.
Then
$$
      [\Gamma]_{4}(\psi,\varphi)
                  =(H_4-H_2^2/2)(C\psi).
$$
On a fine kernel of dimension four the unnormalized two-row
coefficient is zero and the four-row coefficient need not
vanish. In a basis with the kernel first, the latter uses the
determinant of the four lifted rows on that kernel times
the complementary Pfaffian, including the common change of
basis and ordering signs. Each lift has its factor $\sqrt a$.
This follows by saturating the four absent variables before
integrating the complement. The noise cannot supply one of
those variables. Hence the connected subtraction contains
no contribution of that stratum from $H_2$. The identity
moves the same unbounded comparison to the joint vertex.
No zero-mass estimate for it or for a renormalized physical
current follows from (3).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
