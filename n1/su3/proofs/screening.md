# Two endpoint estimates on the same SU(3) history

OpenAI Codex, 2027-01-01. Use [stationary](stationary.md) at the
stated precision with $n_s=n_0 3^i L^s$. The comparison arguments
are [the baseline screening sum](../../research/overlap_adjoint_20261205/overlap_occupied_screening_dec24.md)
and [the gauge endpoints](../../research/overlap_adjoint_20261205/overlap_occupied_running_dec24.md).
For every consecutive interval of $m$ steps, uniformly in start,
period and depth, we obtain
\[
 \left|\sum_{s\le j<s+m}u_{g,j}
              +m\,\frac{33}{4\pi^2}\log L\right|\le2C_g,\qquad
 \left|\sum_{s\le j<s+m}u_{f,j}
              -m\,\frac{3}{2\pi^2}\log L\right|\le Z_L.              \tag{1}
\]
All the increments in (1) are stationary. They only fix the
centers of the integrated problem.

## 1. Physical fermionic endpoint

Label axes $0,1,2,3$ in their original order. Use
$X=i\sqrt{3/2}\,\mathrm{diag}(1,-1,0)$ of norm one and
$T=-i\,\mathrm{ad}X$. Its eigenvalues are two zeros,
$\pm2\sqrt{3/2}$ and twice $\pm\sqrt{3/2}$, so $\operatorname{Tr}T^2=18$.
Let $P=P_M$ be the smooth band and $C_s$ the stationary displacement.
Near identity the actual action on the occupied bra is
\[
 I_s-\tfrac12\log\det H,\qquad
 A=P_+(1+C_s)P,\quad H=AA^*+1-P_+ .
\]
Indeed the free plus Gram is $1/(1+|v_M|^2)$ and all momenta lie
in $q(\mathbb Z+1/2)^4$ for $q=2\pi/n_s$, avoiding the pole.
The real compression has positive determinant in a neighborhood
of identity. Half the Gram logarithm accounts for the **single**
paired determinant.

Let $\Pi_s(k)$ denote the sum of Hessians on $X\cos(k\cdot x)$
and $X\sin(k\cdot x)$ in direction 1. The longitudinal sum
$\Pi_s(qe_1)$ vanishes by periodic gauge covariance and zero
linear response. Put $J_s=\Pi_s(qe_0)/(n_s^4 q^2)$.
For $r=|p|$, $D_\mu=iP_+\gamma_\mu$ the band slope gives
\[
 A_0(p)=\tfrac12 p_\mu D_\mu+O(r^2),\qquad
 H_0(p)^{-1}|_+=4/r^2+O(1/r).
\]
The estimates hold through three derivatives with a power
$r^{-1}$ per derivative by the uniform strip, positive lower
bound $c r^2$ and inversion. The first variation $V(k,p)$ of
$A$ from $p$ to $p+k$ has uniformly bounded momentum derivatives
using lifted offsets for every marked link and signed paths.
The mesh Ward identity at $p_*=(q/2,q/2,q/2,q/2)$ is
\[
 (1-e^{iq})V(qe_1,p_*)=(iT)A_0(p_*)-A_0(p_*+qe_1)(iT).
\]
Hence $V(k,p)=D_1\otimes T/2+O_L(r+q)$ for $|k|\le q$.
This includes the graph vertex. At $k=qe_a$ variation of both
factors of $AA^*$ gives
$(2p_1P_++qD_aD_1^*)\otimes T/4+O_L((r+q)^2)$ by Clifford
multiplication. At $r\ge3q$ the error through two external
derivatives costs $C_L r^{2-j}$.

The mixed Hessian has trace
$\operatorname{Tr}(H^{-1}\dot H H^{-1}\dot H-H^{-1}\ddot H)/2$.
The two phases give weight $1/4$ per signed transfer in the
first trace. Its leading summand before this weight is
\[
 B_a(p,q)=2\operatorname{Tr}T^2
       \frac{4p_1^2+q^2+4\delta_{a1}p_1q}{r^2|p+qe_a|^2}.
\]
The spin trace contributes two, and the inverse factors cancel the
two vertex denominators. With $\omega=p/r$, the sum of the two
signs for direction 0 minus that for 1 divided by $4q^2$ is
\[
 \frac{\operatorname{Tr}T^2}{r^4}
  (16\omega_1^2\omega_0^2-16\omega_1^4+8\omega_1^2)+O(qr^{-5}).
\]
Mixed leading/error terms gain at least one $r$ before the second
derivative. The common value at zero momentum and odd terms
cancel, leaving an error $\le C_L r^{-3}$. In the second trace
the fixed inverse costs $C r^{-2}$ and the vertex has bounded
second derivatives. The local scalar response costs $O_L(1)$
after the same subtraction, including coincident derivatives.
For $r<3q$ only boundedly many sites occur, all shifted momenta
have norm at least $q/2$ and the cost after division by $q^2$ is
$O_L(q^{-4})$ per site. The measure per site is $1/n_s^4$.
On dyadic shells the mass is $O(r^4)$ and the leading Riemann
error has the same $C q r^{-5}$ bound, giving bounded total
errors. The angular moments $1/4,1/8,1/24$ of $\omega_1^2,
\omega_1^4,\omega_1^2\omega_0^2$ give
\[
 J_s=\frac{18}{8\pi^2}\left(\frac{16}{24}-\frac{16}{8}
                               +\frac84\right)\log n_s+O_L(1)
      =\frac{3}{2\pi^2}\log n_s+O_L(1).                             \tag{2}
\]
In the finite derivative estimate the constant $O(q)$ discrepancy
of the vertex at zero is held fixed as the external argument
varies. No off-mesh Ward identity is invoked.

On the stationary response the fine bra factors exactly into
the transfer determinant and the displaced coarse bra. The
Taylor errors of stationary (1) cost at most
$C_L n_s^{10}e^{-c_L n_s}$ in the Hessian by the inverse bound,
still exponentially small in intensive units. The quadratic lift
drops out by vanishing first derivative. Gradients drop out by
gauge invariance. The centered lift of the transverse wave in
Theorem 8.1 preserves polarization by (8.15), its longitudinal
term being proportional to the zero divergence. At the principal
alias its amplitude is $1/L+O_L(q)$, elsewhere $O_L(q^2)$.
Only opposite momenta pair. The absolute response per fine site
at any alias costs $\le C_L(1+\log(Ln_s))$ by Cauchy–Schwarz and
the squared inverse sum $\sum(1+r^{-4})/(Ln_s)^4$.
The principal scale factor is $L^4 L^{-2}L^{-2}=1$ and the unit
gauge kinetic response is $1+O_L(q)$. Thus
\[
 |J_s+u_{f,s}-J_{s+1}|\le C_L (1+\log n_s)/n_s .
\]
Sum this geometric error first and apply (2) at the two ends.
This proves the second inequality of (1).

## 2. Pure stationary contribution

Use the gauge calculation in
[pure-gauge stationary running §§1–2](../../research/overlap_november_uv_suppliers_20270102/pure_gauge_running_and_positivity_descent.md).
Its matter content plays no role in this step. In the auxiliary
period limit let $P_s(d)$ be the transverse $t^2$ coefficient
on opposite waves $X e^{\pm it x_0}$ in direction 1, per site, of
\[
 \tfrac12\log\det_d(H_{\rm cl}+R R^*)-\log\det_d(R^*R).
\]
Here $R$ is the site gauge tangent, $H_{\rm cl}$ the left-link
Hessian on the unmasked classical history and the compression
retains $|p_3|>d$. At fixed cut both determinants have a gap by
the transverse ellipticity and the longitudinal gauge square.
The external shifts preserve this cut. Hence the intensive traces
converge to integrals and admit differentiation under the integral.

Apply Lemma 9.5 (9.44) of
[symbol jets §4](../../research/overlap_november_uv_suppliers_20270102/stationary_recursion_and_symbols.md)
to the vector and ghost symbols.
Its fixed unscaled bounds are those of stationary §2. At
$C_*\mu\le r\le r_*$ and external arguments $\le c_* r$
the jet errors for $j=0,1,2$ fields cost
$C r^{2-j}(r+\mu^2/r^2)$. In the two-inverse response the two
vertices have size $O(r)$, in the one-inverse response the
quadratic vertex is bounded. An inverse costs $O(r^{-2})$ and
an inverse discrepancy gains the relative error above by the
resolvent identity. Two momentum derivatives by Cauchy thus
give $C(r^{-3}+\mu^2 r^{-6})$. Take the auxiliary mass to zero
at fixed $r>0$. Away from zero the bounds are uniform. For
$-D^2\delta_{ij}+2\operatorname{ad}F_{ji}$ and the scalar
$-D^2$, the homogeneous term is
$4\operatorname{Tr}T^2(\omega_1^2-4\omega_1^2\omega_0^2-1)/r^4$.
Indeed half the four diagonal vector traces minus the ghost
leaves one orbital trace. Expansion of
$-4p_1^2/(r^2|p+te_0|^2)$ gives its first two angular terms.
The two skew off-diagonal entries of the spin vertex give
$-4/r^4$ and the cross trace is zero. The tadpole has no $t^2$
term. The dyadic slab error is bounded by $Cd/r$ per shell
and $r^{-3}$ is integrable. Consequently
\[
 |P_s(d)+33\log(1/d)/(4\pi^2)|\le C_g
\]
since $4\cdot18(1/4-4/24-1)/(8\pi^2)=-33/(4\pi^2)$.

For the endpoint difference take cuts $\operatorname{dist}(Lp_3,
2\pi\mathbb Z)>\rho$ on the fine mesh and $|p_3|>\rho$ on the
coarse one. These select the same coarse translation characters.
Undo the tree gauge on the stationary fine field **and frame**.
The centered lift and the two test waves are invariant in the
cut direction under cell translations. Thus off-diagonal blocks
between retained and discarded characters vanish through first
field order. A lost product has two crossings so the restricted
determinant identities hold through second order, also for inverses
by block elimination.

The first elimination uses the gapped high slice with completion
$\mathcal L$ of (9.9). If $R_f$ is the high gauge tangent including
frames and $D_f$ the fine-link gauge condition, the shear
$1+R_f(\mathcal L R_f)^{-1}(D_f-\mathcal L)$ carries one completion
to the other. The stationary Hessian annihilates $R_f$ in the high
and cross blocks. The shear determinant ratio cancels the ghost
ratio. The Schur complement is the Hessian of the stationary
action plus the coarse gauge square. Theorem 9.1 matches the
classical action through degree four, hence this Hessian through
degree two. This gives the fixed-coarse high contribution plus
$P_s(\rho)$. In the other elimination use the predicted coarse
background. If $u,f,w$ denote fine links, frame and coarse link
variations and $Du+M f$ the prediction with $M$ the coarse
gauge tangent, change to $u,M^*w,w-Du-Mf$. The three precisions
are the fine completed Hessian, identity and $\alpha I$.
The Jacobian $\det(M^*M)$ cancels the coarse ghost.

The two backgrounds differ by $-\alpha^{-1}K'(te_0)B=O_L(t^2)$
to first field order. To control the cross term keep the two
coarse arguments independent. A simultaneous gradient independent
of coordinate 3 is a joint gauge tangent because its stationary
lift differs from its gauge lift by a high gauge tangent by the
slice gap. This tangent can be averaged in the cut direction.
Covariance and zero linear term kill this simultaneous gradient
against either independent argument. In the period limit at fixed
cut divide by $e^{iu}-1$ for a longitudinal wave $ue_1$ and take
$u\to0$. Continuity of the gapped integral kills the constant
simultaneous polarization. Hence the cross term is $o(t^2)$.
As in §1 the principal rescaling is one and nonprincipal pairs
are $O_L(t^4)$ at fixed cut. At $\rho=Ld$ the extra fine slabs
shrink away from the pole. The uncut high response is precisely
$u_{g,s}$ by (7.2) since both loop remainders have zero quadratic
momentum coefficient and the finite mesh error vanishes before
taking momentum derivatives. We obtain
\[
 u_{g,s}=\lim_{d\downarrow0}[P_{s+1}(d)-P_s(Ld)].
\]
Use successive cutoffs $d,Ld,\ldots,L^m d$ for a fixed interval
before taking the limit. Only two bounded endpoint errors remain.

## 3. Centers

Write $\ell=33\log L/(4\pi^2)$,
$y_s=x+s\ell$, $c_s=x-\sum_{j<s}(u_{g,j}+u_{f,j})$.
Then
\[
 |c_s-x-\tfrac9{11}s\ell|\le 2C_g+Z_L,\qquad
 \tfrac34 y_s\le c_s\le\tfrac32 y_s
\]
after choosing $x\ge 8(2C_g+Z_L+1)$. The predicted inverse
coupling slope is $27/(4\pi^2)$, or $9$ in conventional units
after multiplication by $4\pi^2/3$. To obtain this slope for
the actual coupling one still needs bounds on the integrated
corrections on the same history.
