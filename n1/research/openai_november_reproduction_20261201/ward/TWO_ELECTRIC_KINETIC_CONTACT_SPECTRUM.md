# Physical kinetic obstruction for a two-electric contact

Let \(K_e\) be the original one-link central kinetic convolution with
\(k_\beta(W)=e^{\beta(q(W)-1)}\), \(W=q+\sum_a w_a I_a\).
Define \(K_{q,e}\) and \(K_{w^2,e}\) by inserting \(q\) and \(\sum_a w_a^2\)
on the **same** step. Trace the exact same-step two-generator
identity over \(a\):
\[
 K_{w^2,e}=-\frac4{\beta^2}C_eK_e+\frac3\beta K_{q,e}.
\]
The first term is the exact symmetrized derivative contribution, not a
counterterm to be dropped. In the spin-\(\ell/2\) Peter–Weyl space,
write
\[
 \lambda_\ell=2e^{-\beta}I_{\ell+1}(\beta)/\beta,\qquad
 r_\ell=I_{\ell+2}(\beta)/I_{\ell+1}(\beta).
\]
These follow from the SU(2) Weyl integral and the ordinary modified
Bessel recurrence; \(I_\nu'=(\nu/\beta)I_\nu+I_{\nu+1}\).
The independent scalar contact has strictly positive ratio on every
representation:
\[
 Q_\ell:=\frac{\lambda_\ell(K_{q,e})}{\lambda_\ell}
        =\frac{\ell}{\beta}+r_\ell>0 .
\]
The **complete** same-factor trace ratio is
\[
 R_\ell:=\frac{\lambda_\ell(K_{w^2,e})}{\lambda_\ell}
        =-\frac{\ell(\ell-1)}{\beta^2}+\frac{3r_\ell}{\beta}.
\]
This identity uses the same \(\beta\) throughout; differentiating
\(e^{-\beta}\) in \(k_\beta\) is why \(K_{q,e}=(1+\partial_\beta)K_e\).

For integer \(\nu\ge1\), the positive series gives
\(0<I_{\nu+1}/I_\nu\le\beta/[2(\nu+1)]\). Also this ratio is
strictly below \(1\): it starts below \(1\) at \(\beta=0^+\),
and its derivative at a hypothetical first upward crossing is
\(- (2\nu+1)/\beta<0\), by the Bessel differential recurrence.
Hence \(R_0>0\) and
\[
 R_\ell<-\ell(\ell-1)/\beta^2+3/\beta ,
 \qquad
 R_\ell<0\quad\hbox{if }\ell(\ell-1)\ge3\beta .
\]
In particular, the negative region is already reached at
\(\ell=O(\sqrt\beta)\), not just in the extreme factorial tail. At
fixed \(\beta\), \(R_\ell\to-\infty\) quadratically while
\(Q_\ell\sim\ell/\beta\). A nonnegative pointwise kinetic kernel
is therefore neither a positive transfer operator nor does it have a
bounded **absolute** relative Loewner comparison with the original
step. It does have \(K_{w^2,e}\preceq(3/\beta)K_e\); the lower order
bound is the one that fails. The absolute comparison with a Casimir
weight follows exactly:
\[
 -\frac{4}{\beta^2}C_eK_e\preceq K_{w^2,e}
 \preceq \frac3\beta K_e .
\]
The sign and relative growth pertain to the complete sum over the
three electric colors on this one heating factor, not to the sign of
a full spinor-marked current.

## Physical Gauss projection and exact mass

Let \(K\) be the original tensor product of all one-link kernels,
including their exact positive spectator eigenvalues. Let
\(A=vF_m^{\rm can}\) be the same original positive gauge-invariant
spatial and full Fock multiplier. At every finite original lattice and
admitted mass, \(A^{1/2}\) and its inverse are bounded (no
volume-uniform inverse is needed). Put \(T=A^{1/2}KA^{1/2}\)
and \(T_{w^2}=A^{1/2}(K_{w^2,e}\otimes K_{\ne e})A^{1/2}\).
For any spatial elementary closed plaquette containing \(e\), the
character of its holonomy in spin \(\ell/2\), tensor the Fock vacuum,
is a normalized nonzero gauge-invariant vector \(v_\ell\).
Each of its four active link factors belongs to the same Peter–Weyl
representation and each spectator to the trivial representation. Thus
both kinetic operators act on it by their actual eigenvalues, with
quotient \(R_\ell\). The vector \(A^{-1/2}v_\ell\) remains in the
physical Hilbert space. On this vector the \(T_{w^2}/T\) quotient is
exactly \(R_\ell\), independently of the fixed original signed mass.
The same applies to \(Q_\ell\) for \(T_q\). This construction leaves
the original transfer and physical Gauss projection unchanged; the
marked step is the same kernel replacement one uses to represent the
contact. In particular a proof using operator majorization uniform in
the normalized external physical states cannot produce an
\(N^{-2}\) current-relative estimate this way. It must exploit the
actual evolved current's representation tails or cancellation against
the other curvature and mass terms.

No arbitrary test vector has been substituted for that evolved
current in a claimed dynamical estimate. The original thermal
normalization is \(Z_N=\operatorname{Tr}_{\rm phys}T^N\), unchanged.
A signed physical history may in fact concentrate where the obstruction
is irrelevant; the argument does not estimate its mass or claim the
original Ward criterion fails. For multiple temporal steps and the
noncentral derivative pieces, all other contacts and ordered histories
still have to be retained.

## The sign change lies on the natural Gaussian spin scale

For any \(\ell_\beta/\sqrt\beta\to u\ge0\), the exact integer-order
integral gives
\[
 \sqrt\beta\, e^{-\beta} I_{\ell_\beta+j}(\beta)
  =\frac1\pi\int_0^{\pi\sqrt\beta}
     e^{-\beta(1-\cos(x/\sqrt\beta))}
     \cos((\ell_\beta+j)x/\sqrt\beta)\,dx
  \longrightarrow\frac{e^{-u^2/2}}{\sqrt{2\pi}}\quad(j=1,2).
\]
Indeed \(1-\cos y\ge2y^2/\pi^2\) for \(0\le y\le\pi\), giving
the same integrable Gaussian majorant on the changing interval.
Consequently \(r_{\ell_\beta}\to1\) and
\(\beta R_{\ell_\beta}\to3-u^2\). Thus the two exact terms
are individually of the same kinetic order and have opposite
sign for \(u>\sqrt3\). The high-spin obstruction cannot be
relegated solely to a deep ultraviolet region in the variable
\(\ell/\sqrt\beta\). This is a kinetic spectral limit, not a
law for the evolved current or the original physical state.
