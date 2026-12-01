# B08: absolute curvature power for the six original bare Ward channels

**Pins.** The actual [PR81 Ward construction, head 43e9be57, lines 3–13 and 42–51](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43e9be571916c970549ea327bff3f362dd98b2b1/n1/research/wilson_compact_ward_root/README.md#L3-L51) uses two projections of each of $\chi,\partial_0^cT_0,\partial_0^cS_0$, with probe $\chi,\chi^E,\chi^B$ and a spatial sum at the sink. The [original Stage30 action, Wilson normalization and exact clover](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43e9be571916c970549ea327bff3f362dd98b2b1/n1/research/stage30_20261124/wilson/ward/current_and_ward.md#L19-L79) uses generators $T_a=-i\sigma_a/2$ and clover $(1/8)\sum_{p}(U_p-U_p^{-1})$. No continuum interpolation or projected-only minor is used here. PR81 §1 already gives the qualitative two-clover curvature power and half-coupling comparison. The independent additions below are explicit coefficient/cofactor constants with all shifted channels accounted for, the full fixed-neighborhood complement cutoff, and a concrete noncentral sharpness test.

## Pointwise absolute envelope through every background kernel

Set $S_p=2(2-\operatorname{tr}_{\bf2}U_p)=4(1-a_0)$ for $U_p=a_0I-i a\cdot\sigma$. The Lie coefficient vector of $(U_p-U_p^{-1})/2$ in the pinned generators is $2a$, so its norm squared is $4(1-a_0^2)\le2S_p$. The clover $F_A(x)$ is the average of four such leaves. Hence Jensen and the distinct physical plaquette leaves in the different planes at the original period give
$$
 \sum_{A}|F_A(x)|^2\le \frac12\sum_{A,p\in\mathrm{clover}_A(x)}S_p
 \le \frac12S_W .
$$
This holds without closeness to identity; orientation reversal and transport preserve the coefficient norm and plaquette trace. For a plane set of size $p$, each Clifford factor has operator norm one, hence the corresponding spinor insertion row has norm at most $\sqrt{p/2}\sqrt{S_W}$. The sizes are $p_\chi=p_S=6$, $p_T=3$, and probe $p_O=6$ (full) or $3$ (electric or magnetic).

The normalized oriented two-source complementary minor is the full skew Pfaffian cofactor. For $M=CD_W$, its operator norm is at most
$$
 \left[\prod_{j=3}^{12V}\sigma_j(D_W)\right]^{1/2}
 \le (8+|m|)^{6V-1}
$$
when singular values are ordered increasingly; the first inequality is equality for the uncontracted cofactor in the pinned unit charge convention. To see it at invertible $M$, use a unitary skew-Takagi congruence: every two-dimensional skew block has two identical singular values, and the Pfaffian times the inverse omits one block in each cofactor singular value. The equality persists by continuity since the cofactor is polynomial through kernels. The Wilson operator norm bound uses the fact that in each direction the two spin projectors split a unitary shift and its inverse. The original $C$ and $C\gamma_0$ are unitary; an absolute trace of a four-component matrix costs at most four times its norm.

Define $J_i$ as the unnormalized oriented integrand amplitude of any of the six channels, *before* multiplying by $e^{-S_W/g^2}$ or dividing by the common signed $Z(m,g)$. At every fixed compact field and every admitted $m$, the full spatial sum and shifted-sink time difference therefore obey
$$
 |J_i(U,m)|\le
 2\sqrt{p_\mathrm{sink}p_O}\,N^3 S_W(U)\,
       \left[\prod_{j=3}^{12V}\sigma_j(D_W)\right]^{1/2}.
$$
In the differentiated sinks the two time shifts each have absolute coefficient $1/2$, so the same envelope holds without paying an extra factor or pretending a time difference differentiates the gauge law. It does not include a canonically rescaled current or the factor $N^k/g^2$ used later.

One implication on any measurable region $R$ is the absolute-value bound
$$
 \int_R |J_i| e^{-S_W/g^2}\,dU
 \le 2\sqrt{p_\mathrm{sink}p_O}\,N^3(8+|m|)^{6V-1}
       \frac{2g^2}{e}\int_R e^{-S_W/(2g^2)}\,dU .
$$
The same factor $S_W$ is available for each fixed finite mass derivative by applying the analytic cofactor norm on a complex mass circle and the Cauchy derivative bound. The estimate neither lower-bounds the original $Z(m,g)$ nor absorbs the required $N$-rescaling, numerical constants, transported-source factors, or determinant conditioning. The differentiated ensemble weights for the physical coupling response are also not covered by this bare insertion bound.

## Fixed-period full-complement consequence, before the signed denominator

The [same PR81, line 86](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43e9be571916c970549ea327bff3f362dd98b2b1/n1/research/wilson_compact_ward_root/README.md#L77-L88) divides **all six** by $g^2$, with $N^4$ for each $c_i$ and $N^5$ for each $\tau_i,s_i$. In the numerator there are no extra inverse powers of $g$ from the shifted sink: the original central difference is $\tfrac12(X(t+1)-X(t-1))$ on the whole current insertion $X$ with the original spin continuation, and the bound pays each absolute coefficient separately. For the projected/rescaled but still **unnormalized** numerator $\widetilde{\mathcal N}_i=(N^{q_i}/g^2)\int_R J_i e^{-S_W/g^2}$ this gives $q_i=4$ or $5$ and
$$
 |\widetilde{\mathcal N}_i|
 \le \frac{4}{e}\sqrt{p_\mathrm{sink}p_O}\,
       N^{3+q_i}(8+|m|)^{6V-1}\int_R e^{-S_W/(2g^2)}\,dU .
$$
Here $S_W e^{-S_W/g^2}\le (2g^2/e)e^{-S_W/(2g^2)}$ is a pointwise inequality; the comparison uses half inverse coupling, not a new estimate of sign.

For the **actual entire complement** of fixed open gauge-saturated neighborhoods of the sixteen central flat orbits, choose a smooth gauge-invariant cutoff which vanishes near the centers and is at least one on that complement (compactness and Haar averaging over the gauge group suffice). The [pinned regular-flat integral, Eq. (2)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43e9be571916c970549ea327bff3f362dd98b2b1/n1/research/wilson_thermal_mass_root/README.md#L27-L52) applied to this cutoff at effective coupling $\sqrt 2\,g$ gives $O_N(g^{d+6})=O_N(g^{9V-3})$ for that positive comparison integral at fixed period. This assumes the removed chart interiors actually contain the central orbits; a computation on a single affine slice would not provide the full-complement coverage. For the actual sixteen chart cutoffs at fixed N=42, the [independent global tree/Haar certificate](ward_global_tree_haar_upper.md) gives the same power with explicit constants and needs no smooth cutoff. Therefore the six absolute rescaled **unnormalized** complements have the same fixed-$N$ geometric power, uniformly over the admitted fixed real mass interval in the displayed numerator bounds. No signed denominator lower bound, running-coupling estimate, explicit small finite-$g$ margin, or normalized Ward response is inferred.

## A regular noncentral flat family: the curvature power one is sharp for an actual channel

Take $N=42$, $t=N/3=14$, time links identity, and all spatial links identity except direction 1:
$$
 U_1(x)=\exp[(a+\varepsilon u_{x_0})T_3],
 \qquad
 a=\frac{1}{100N},\quad
 u_j=\mathbf1_{j=1}+\mathbf1_{j=t+1}.
$$
At $\varepsilon=0$ this is the regular noncentral flat anchor with spatial cycle $\exp(T_3/100)$, outside the sixteen tiny central charts. All backgrounds along the path live in a common Cartan. Each of the four time transitions adjacent to the two isolated spikes changes the spatial generator by $\pm\varepsilon$. Thus the exact action is $16N^3(1-\cos(\varepsilon/2))$, and in plane $01$ the clover at times $0$ and $t$ has neutral coefficient $\sin(\varepsilon/2)$ (same orientation both times). Every other clover plane is zero.

Choose the original $c_2$ projection $C\gamma_0$ with electric probe $\chi^E$. Both curvature rows pick only the neutral gluino; its links act as identity for the whole path, regardless of what they do to the two charged colors. Spatial summation selects the exact neutral zero spatial momentum. At $m=0$ and $0<t<N$, the neutral temporal Wilson inverse on that component has kernel $\gamma_0/2$ at $(t,0)$: the two spin projectors give geometric sums of the opposite temporal shifts with $T^N=-I$. The spin factor has absolute value $2$ because $(\gamma_0\gamma_1)\gamma_0(\gamma_0\gamma_1)=\gamma_0$ and $\operatorname{tr}\gamma_0^2=4$. The pinned source transpose supplies only the overall sign. Therefore the unnormalized oriented amplitude obeys
$$
 |J_{c_2,\chi^E}(U_\varepsilon,0)|
 =2P_0(U_\varepsilon)\sin^2(\varepsilon/2)
$$
for sufficiently small $\varepsilon$, with the **full** original vacuum Pfaffian still present. At the anchor it is strictly positive (neutral spin seam persists, charged spatial holonomy is noncentral and rules out a parallel charged mode), so continuity gives
$$
 \lim_{\varepsilon\to0}\frac{|J_{c_2,\chi^E}(U_\varepsilon,0)|}{S_W(U_\varepsilon)}
   =\frac{P_0(U_0)}{4N^3}>0 .
$$
This rules out a uniform pointwise improvement to $S_W^{1+\eta}$ for all six channels on a neighborhood of this omitted flat, even though the exact-flat amplitudes are all zero. It does not exclude cancellations in the integral or better vanishing of other channel combinations.

### Exact algebra and thermal-seam check

The fixture below checks the ordered leaves, the number of nonzero actions, the exact signed neutral temporal inverse and Clifford trace. The anchor's exact topological comparison is analytic above; rational arithmetic below uses an independent rational Cartan baseline and does not simulate a fermion gauge measure.

~~~python
from fractions import Fraction as F
import sympy as s
N=42; t=14
one=(F(1),F(0))
def mul(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def inv(a): return (a[0],-a[1])
h=(F(99,101),F(20,101)); bump=(F(9999,10001),F(200,10001))
assert mul(h,inv(h))==mul(bump,inv(bump))==one
orbit=[mul(h,bump) if j in (1,t+1) else h for j in range(N)]
p=[mul(orbit[(j+1)%N],inv(orbit[j])) for j in range(N)]
assert sum(q!=one for q in p)==4
assert sum(4*(1-q[0]) for q in p)==16*(1-bump[0])
for j in (0,t):
    # Two equally oriented clover leaves at each neighboring time.
    leaves=[p[j],p[j],p[(j-1)%N],p[(j-1)%N]]
    assert sum(2*q[1] for q in leaves)/4==bump[1]
def powers(direction,x):
    val=[0]*N; sign=1
    for _ in range(N):
        val[x]=sign
        y=(x+direction)%N
        if (x,y) in ((0,N-1),(N-1,0)): sign=-sign
        x=y
    return val,sign
# T_{x,x+1}=1, except the seam, and gamma0+ takes the inverse shift.
f,fs=powers(+1,t); b,bs=powers(-1,t)
assert (fs,bs,b[0],f[0])==(-1,-1,1,-1)
g0=s.diag(1,1,-1,-1)
I=s.I
g1=s.zeros(4); g1[:2,2:]=I*s.Matrix([[0,1],[1,0]])
g1[2:,:2]=-I*s.Matrix([[0,1],[1,0]])
B=g0*g1
Y=(b[0]*(s.eye(4)+g0)+f[0]*(s.eye(4)-g0))/4
assert Y==g0/2 and s.trace(g0*B*Y*B)==2
assert 2*bump[1]**2/(16*N**3*(1-bump[0]))==(1+bump[0])/(8*N**3)
print("exact Abelian clovers, four action transitions, thermal seam and spin trace: pass")
~~~
