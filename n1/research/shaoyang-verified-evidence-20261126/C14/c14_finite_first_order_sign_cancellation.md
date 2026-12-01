# Finite Wilson–Majorana regulator: the negative sign sector is higher order in the mass reflection

This supplements [finite mass reflection](c14_finite_average_sign_mass_reflection.md), [the crossing gate](c14_negative_sign_crossing_gate.md), and [the denominator bridge](c14_reflection_scaling_denominator_bridge.md). It uses the original finite compact adjoint Wilson operator and original gauge factor for both signs. It proves quantitative first-order cancellation at every fixed finite regulator; it does not control how the coefficient scales as the cutoff is removed.

## Pointwise suppression on the whole negative sector

Let $D_W(m)=D_0+mI$ and $\delta=-m\in(0,1/2592]$. The real normalized Pfaffian has its calibrated positive sign at positive mass. At zero, exact common shift-fixed site-color modes occur with four spin coordinates and give even Pfaffian order. The crossing-gate proof therefore gives, whenever $P(-\delta,U)<0$, a real eigenvalue $t\in(0,\delta)$ of $D_0$ at an interior sign-changing mass $-t$.

At that crossing the original Majorana matrix $CD_W(-t)$ is skew and its dimension is even. Its nullity is even, and because $C$ is invertible, $\dim\ker D_W(-t)\ge2$. The two-dimensional subspace is an exact scalar-action subspace of $D_W(-\delta)$ with eigenvalue $t-\delta$. By min–max for the positive Gram, the two smallest singular values are at most $\delta-t$. This elementary skew-rank argument requires no normality of $D_0$ or independently established Kramers degeneracy.

To control four singular values, let $K_{\rm sc}=\sum_\mu[I-(T_\mu+T_\mu^*)/2]$ be the Hermitian Wilson part on site-color space, with original spin-independent unitary shifts $T_\mu$. The real crossing gives a unit spin-color vector with $\langle K_{\rm sc}\otimes I\rangle=t$; hence a normalized lowest scalar eigenvector $f$ exists with $\kappa=\langle f,K_{\rm sc} f\rangle\le t$. For each spin vector $u$, use the exact Wilson projectors $P_\mu^\pm=(I\pm\gamma_\mu)/2$. In one direction the two spin legs are orthogonal, and unitarity gives
$$
 \left\|\left[I-(T_\mu\otimes P_\mu^-+T_\mu^*\otimes P_\mu^+)\right](f\otimes u)\right\|^2
 =
 \|(I-T_\mu)f\|^2\|u\|^2 .
$$
(The opposite convention interchanges $P_\mu^\pm$ with no change.) Now $\sum_\mu\|(I-T_\mu)f\|^2=2\kappa$. Summing the four terms by Cauchy gives $\|D_0(f\otimes u)\|\le\sqrt{8\kappa}\|u\|$. Therefore on the **four-dimensional** trial space $f\otimes\mathbb C^4$, one has $\|D_W(-\delta)(f\otimes u)\|\le(\sqrt{8t}+\delta)\|u\|$. The four smallest singular values are at most this quantity. Combining the two independent min–max conclusions, without requiring the trial spaces to intersect, bounds the product of the four smallest singular values by $(\delta-t)^2(\sqrt{8t}+\delta)^2$.

The full operator norm is at most $M=8+\delta$, because each directional combined shift is unitary. The normalized Pfaffian modulus is the square root of the product of the $12V$ singular values. Thus everywhere in the negative region, with any witnessed interior crossing $t$,
$$
 |P(-\delta,U)|
 \le (\delta-t)(\sqrt{8t}+\delta)\,(8+\delta)^{6V-2}.
$$
The expression $(\delta-t)\sqrt t$ is maximized at $t=\delta/3$. Consequently a crossing-independent form is
$$
 |P(-\delta,U)|
 \le B(\delta)(8+\delta)^{6V-2},
 \qquad B(\delta)=\frac{4\sqrt6}{9}\delta^{3/2}+\delta^2.
$$
This is valid even if additional crossings or further low singular values exist; it does not use their probabilities. Zero-Pfaffian fields contribute zero exactly.

## Consequence for the original thermal denominator

Write $w(U)$ for the unchanged bare positive Wilson gauge weight and $Z_g=\int w(U)dU$. Then
$$
 0\le Z_{\rm abs}(-\delta)-Z(-\delta)
 =2\int w(U)(-P(-\delta,U))_+\,dU
 \le2 B(\delta)(8+\delta)^{6V-2}Z_g.
$$
The pinned finite thermal trace stays positive, and $Z(-\delta)\ge (1-\delta)^{6V}Z(0)$ by canonical transfer comparison. At every fixed finite $V$, with unchanged gauge weight, it follows that
$$
 \log\!\frac{Z_{\rm abs}(-\delta)}{Z(-\delta)}=O_V(\delta^{3/2})=o_V(\delta).
$$
In the exact reflected-pressure identity of the denominator bridge this is cancellation of the entire linear reflected mass contribution, **including the unrestricted negative-sign region**. More explicitly, at fixed finite regulator $h(m)=\partial_m\log Z(m)$ is smooth near zero, so $\int_{-\delta}^{\delta}h(m)\,dm=2\delta h(0)+O_V(\delta^3)$, and the reflected mass determinant expectation has logarithm $-2\delta h(0)+O_V(\delta^{3/2})$. This is not a claim of analytic absolute pressure beyond first order or of a uniform expansion on a cutoff sequence. The coefficient above still uses $M^{6V-2}Z_g/Z(0)$; removing it would require determinant-weighted control of the remaining spectrum or a better normalized negative-sector proof. No absolute source norm estimate follows.

## Exact local algebra control

The following rational/symbolic check exercises the four-spin projected-shift norm for nontrivial rational orthogonal shifts, with the Stage30 gamma representation, and an even-nullity skew crossing control. It does not purport to find a negative field.

~~~python
import sympy as s
I=s.I; R=s.Rational
Z=s.zeros(2)
eps=s.Matrix([[0,1],[-1,0]])
pauli=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
def blocks(a,b,c,d):
    return a.row_join(b).col_join(c.row_join(d))
gam=[s.diag(1,1,-1,-1)]+[blocks(Z,I*p,-I*p,Z) for p in pauli]
C=blocks(Z,eps,eps,Z)
assert C.T==-C and C.det()==1
cross=s.diag(eps,Z)
assert cross.T==-cross and len(cross.nullspace())==2
for g in gam:
    T=s.Matrix([[R(3,5),R(-4,5)],[R(4,5),R(3,5)]])
    pm,pp=(s.eye(4)-g)/2,(s.eye(4)+g)/2
    V=s.kronecker_product(T,pm)+s.kronecker_product(T.T,pp)
    assert V.H*V==s.eye(8)
    W=s.eye(8)-V
    assert W.H*W==s.kronecker_product((s.eye(2)-T).T*(s.eye(2)-T),s.eye(4))
d=R(1,32); t=d/3
assert s.simplify((d-t)*s.sqrt(8*t)-(4*s.sqrt(6)/9)*d**R(3,2))==0
print("four exact projector-shift tests, even skew nullity, and optimized crossing factor: pass")
~~~
