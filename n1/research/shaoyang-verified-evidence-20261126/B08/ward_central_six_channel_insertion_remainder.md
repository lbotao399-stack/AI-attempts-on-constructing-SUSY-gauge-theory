# B08 central cone: an absolute six-channel insertion remainder

**What is bounded.** At fixed period, compare all six projected bare two-gluino **unnormalized** integrands with the explicitly frozen-cofactor, linear-plus-constant-commutator insertion in the central chart. The gauge action and Haar density on both sides of this particular comparison remain the **actual** ones. This is not a Taylor bound for the full partition, the normal Gaussian action, or the gauge Jacobian. It does not derive a normalized or finite-coupling Ward root.

Use the [exact clover leaves and Wilson stencil, Stage30 at PR81 head 43e9be57](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43e9be571916c970549ea327bff3f362dd98b2b1/n1/research/stage30_20261124/wilson/ward/current_and_ward.md#L19-L79), and the [six-channel projections and $N^q/g^2$ scaling in original PR81](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43e9be571916c970549ea327bff3f362dd98b2b1/n1/research/wilson_compact_ward_root/README.md#L3-L51). The [central cone geometry](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43e9be571916c970549ea327bff3f362dd98b2b1/n1/research/wilson_thermal_mass_root/README.md#L27-L54) already gives a qualitative limit. The additions here are leafwise estimates with named constants, the resulting two radial error powers, and an exact counterexample to a uniform pointwise-in-radius power of $g$.

## Leafwise Taylor estimate with the commutator retained

Work in actual link coordinates $U_e=\xi_e\exp(A_\mu+Y_e)$ at any of the sixteen flat central sign backgrounds $\xi$. Write constant rows $A_\mu=a_\mu n+z_\mu$ in unit $T_a=-i\sigma_a/2$ coefficients, using the longest row direction $n$. Let $r=\max_\mu|A_\mu|$, $z=\max_\mu|z_\mu|$, $y=\max_e|Y_e|$, $R=r+y\le1/8$, and $b=rz+y$. The four physical clover leaves have no leftover center plaquette sign. Let $F_0$ denote the true linear clover curl of $Y$ plus $[A_\mu,A_\nu]$ in each plane. Then
$$
 |F-F_0|\le 4r^2z+8ry+4y^2\le 8Rb,\qquad |F_0|\le4b,\qquad |F|\le5b
 \tag{1}
$$
per plane, in the original Lie coefficient norm.

For the part depending on $Y$, apply the anti-Hermitian map $(P-P^*)/2$ to the actual product of four exponentials in each leaf. In operator norm the mixed second derivative of the product on real anti-Hermitian inputs is bounded by $(\sum_j\|B_j\|)(\sum_j\|C_j\|)$: the mixed derivative of a single exponential is bounded by $\|B_j\|\|C_j\|$ by its two ordered simplex integrals, and the cross-factor derivatives give the remaining sum. All unchanged exponentials are unitary. The generator operator norm is half its coefficient norm. Integrating the mixed derivative between the ambient $(A,sY)$ and zero, then converting the anti-Hermitian output to coefficients, gives $2(2y)(2r+y)=8ry+4y^2$ for $F(A,Y)-F(A,0)-D_YF(0,0)Y$.

For the constant rows, the double identity $[e^A,e^B]=\int_0^1\int_0^1 e^{(1-s)A}e^{(1-t)B}[A,B]e^{tB}e^{sA}\,dt\,ds$ follows by integrating commutators one exponential at a time. Right-multiply by $e^{-A}e^{-B}$ to get the group commutator less identity. Each summand's product of unitary factors differs from the naked $[A,B]$ by a telescoping operator cost at most $2(\|A\|+\|B\|)\|[A,B]\|$. This works also for the cyclically related oriented leaves with sign-reversed rows. The anti-Hermitian projection is a contraction and preserves $[A,B]$. In coefficients the bound is $(|A|+|B|)|A\times B|\le4r^2z$, using $|A\times B|\le 2rz$. The clover is the average of the four equally oriented leaves, and $|D_Y F(0,0)Y|\le4y$. These facts prove (1) without using a uniform $O(R^3)$ remainder on a long annulus.

## All six shifted or unshifted contractions

Let $k=6V-1$, $M=8+|m|$, and $\mathcal C(U,m)$ be the full oriented two-source polynomial Pfaffian cofactor, in the original normalization. Skew Takagi decomposition plus continuity through every root gives $\|\mathcal C\|\le M^k$, including for complex skew matrices whose operator norm is at most $M$. Along the straight interpolation from $CD_W(\xi,m)$ to $CD_W(U,m)$ the skew difference $E$ has $\|E\|\le8R$, by the eight adjoint hops. Their norms at the real endpoints and real interpolation are at most $M$. Cauchy's derivative inequality in the complex line of this matrix interpolation at radius $M/(k\|E\|)$ gives
$$
 \|\mathcal C(U,m)-\mathcal C(\xi,m)\|
 \le 8\,\mathrm e\,k\,R\,M^{k-1}.
 \tag{2}
$$
Here the Pfaffian cofactor is homogeneous of degree $k$, and $(1+1/k)^k\le\mathrm e$. If $E=0$ there is no difference.

Define the leading insertion $J_i^0$ by replacing both original clover rows by $F_0$ and the full two-source cofactor by $\mathcal C(\xi,m)$, retaining the spatial sum, spin trace, and both shifted sink fields separately. Write $p_s=6,3,6$ for the $\chi,T,S$ sink plane counts and $p_o=3$ or $6$ for the chosen probe. Unit spin Clifford multipliers and the four-dimensional trace give, from (1)–(2),
$$
 |J_i-J_i^0|
 \le C_i\, R (rz+y)^2,\qquad
 C_i=4N^3p_sp_o\left(72M^k+128\,\mathrm e\,kM^{k-1}\right).
 \tag{3}
$$
For each shifted current the absolute time-difference coefficients sum to one; no second $1/g$ is paid. The factor 72 comes from $8(5+4)$ for the two clover replacements, and 128 from $8\cdot4^2$ for the frozen cofactor. This is a pointwise pre-normalizer bound for each of the six original projections; no probability or sign condition on the background is needed.

## Conditional central/core integration with explicit parameters

Assume a single central chart (or a covered finite family, summed over its chart labels) with the named inputs:
- apart from an angular/longitudinal variable of total integration volume at most $H$, the normalized Haar upper density is $J r^5\,dr\,d^6Z\,d^dY$, $d=9(V-1)$, where $|Z|^2=\sum |z_\mu|^2$;
- the actual action satisfies $S_W\ge\kappa(r^2|Z|^2+\|Y\|_2^2)$, $\kappa>0$;
- $0\le r\le R_c\le1/8$, $R=r+y\le1/8$, and $|Z|\le\sqrt3 r$. If the input bounds only the combined link coordinates by $\bar R$, then $r\le\bar R$, $y\le2\bar R$ and $R\le3\bar R$ by subtracting the row means.

These are the explicit central-model assumptions for this comparison, not a derivation of usable numerical $J,H,\kappa$ over an arbitrary larger domain. Define Gaussian moments
$$
 G_j(k',\kappa)=\int_{\mathbb R^{k'}}(1+\|x\|)^j
                e^{-\kappa\|x\|^2}d^{k'}x,
$$
computable from finite binomial sums of radial gamma integrals. Write $q_i=4$ for $c_i$ and $5$ for $\tau_i,s_i$.

For $r\le\sqrt g$, $z\le r$ and $Y=g\widehat Y$ give $b\le g(1+\|\widehat Y\|)$ and $R\le\sqrt g(1+\|\widehat Y\|)$ when $0<g\le1$. The six-dimensional $Z$ ball has volume at most $27\pi^3r^6/6$, so after integrating $r^{11}$,
$$
 \frac{N^{q_i}}{g^2}\int_{\mathrm{core}} |J_i-J_i^0|e^{-S_W/g^2}\,dU
 \le HC_iJN^{q_i}\frac{27\pi^3}{72}\,G_3(d,\kappa)\,
      g^{d+6+1/2}.                                                   \tag{4}
$$

For $\sqrt g<r\le R_c$, rescale $Z=(g/r)\widehat Z$ and $Y=g\widehat Y$. The measure becomes $g^{d+6}\,dr/r$ times $J$ and the Gaussian comparison. The shape factor satisfies $b/g\le\|\widehat Z\|+\|\widehat Y\|$ and $R\le r+g\|\widehat Y\|$. Then
$$
\begin{aligned}
 \frac{N^{q_i}}{g^2}\int_{\mathrm{annulus}} |J_i-J_i^0|e^{-S_W/g^2}\,dU
 &\le HC_iJN^{q_i}G_2(6,\kappa)\,g^{d+6}\\
 &\quad\times\left[
 R_cG_2(d,\kappa)+g\log_+(R_c/\sqrt g)G_3(d,\kappa)\right].
\end{aligned}                                                        \tag{5}
$$
Thus the core gains a half power at fixed $N$, and the annulus gains a radius factor instead of the leading radial logarithm. Neither (4) nor (5) replaces the separate action/density approximation, actual signed vacuum lower bound, or finite-$g$ Ward determinant margin. The huge $C_i$ is explicit but not small or uniform as the cutoff is removed.

## Exact obstruction to a naive uniform higher-order Taylor claim

Take constant $A=rT_1$, $B=zT_2$, $Y=0$. The derivative in $z$ at zero of the four-leaf clover is $\tfrac12(\operatorname{Ad}(e^A)-\operatorname{Ad}(e^{-A}))T_2=\sin(r)T_3$. The bilinear model gives $rT_3$. Thus for any fixed $r\in(0,R_c)$, along the normal scaling $z=g/r$,
$$
 F_{12}/g\longrightarrow \frac{\sin r}{r}T_3,\qquad
 F_{0,12}/g=T_3.
$$
Their difference is nonzero as $g\downarrow0$ at fixed radius. There is no uniform pointwise $O(g^\eta)$ remainder for this divided clover over an entire fixed-radius annulus, for any $\eta>0$. The small-radius or radial-integrated estimate is the correct lever. Dropping the commutator entirely also fails, including when $r\to0$ slowly enough, since the leading $\sin r/r$ tends to one.

### Exact checks

~~~python
import sympy as s
I=s.I; Q=s.Rational
T1=-I*s.Matrix([[0,1],[1,0]])/2
T2=-I*s.Matrix([[0,-I],[I,0]])/2
T3=-I*s.diag(1,-1)/2
assert T1*T2-T2*T1==T3
u=Q(1,100)
c,sn=(1-u*u)/(1+u*u),2*u/(1+u*u)
E=c*s.eye(2)+2*sn*T1
assert E.H*E==s.eye(2)
# Four positively oriented leaf derivatives, plus projection.
leaf1=E*T2*E.H-T2
leaf2=T2-E.H*T2*E
actual=(leaf1+leaf2)/2
assert s.simplify(actual-(2*c*sn)*T3)==s.zeros(2)
assert 2*c*sn==Q(3999600,100020001)
assert Q(8)*(Q(5)+Q(4))==72
assert Q(8)*Q(4)**2==128
assert Q(27,6)*Q(1,12)==Q(27,72)
print("four-leaf rational slope, six-channel bound constants, and core radial factor: pass")
~~~
