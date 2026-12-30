# Finite criteria and their converse

Use [the original ratio](original.md) $F_m(z)=\mathbb E_{\pi_m} e^{z\nu/2}$ at positive mass $m$. Define
$$
 H_m(s)=F_m(s)\quad(s\in\mathbb R),\qquad
 V_m=\mathbb E_{\pi_m}\nu^2,\qquad
 V_m(s)=\mathbb E_{\pi_m}\nu^2 e^{|s\nu|/4}.
$$
The index has a finite, cutoff-dependent range. No uniform support bound or centering is assumed. In Lean `response`, `moment` and `strong` denote these three quantities.

## 1. Short and fixed steps

For $C(x)=e^x+e^{-x}-2$, [Excess](WardImbalanceExcess.lean) and [Remainder](WardImbalanceRemainder.lean) prove
$$
 x^2\le C(x),\qquad 12(C(x)-x^2)\le x^2 C(x).
$$
Pair the even exponential terms. On shifting the tail by two, the first factorial ratio costs $1/(4\cdot3)$ and the others cost less. Thus with $D_m(s)=H_m(s)+H_m(-s)-2$ one has $s^2 V_m\le4D_m(s)$. For $s=1/\#\text{slots}$ the index bound gives $|s\nu/2|\le1/2$, whence [Moment](WardImbalanceMoment.lean) also gives
$$
 s^2 V_m\le4D_m(s)\le(48/47)s^2 V_m .
$$
This is an unconditional finite comparison. Its short step requires very high relative precision in the partition values.

A fixed step controls an exponential weight. The identity
$C(2x)=C(x)(2+e^x+e^{-x})$ gives $x^2 e^{|x|/2}\le4 C(x)$ by applying the lower bound at $x/2$. Hence $s^2 V_m(s)\le16D_m(s)$.

For $x>0,h_0\ge0$ the inequality $3h_0\le h_0^3/x^2+2x$ follows by expanding $(x-h_0)^2(2x+h_0)$. Set $x=e^{s\nu/2}$ and $h_0=H_m(s)$. Taking [the ordinary expectation](WardImbalanceConvex.lean) yields
$$
 H_m(s)\le H_m(s)^3H_m(-2s)=:P_m(s).
$$
With $Q_m(s)=(P_m(s)+P_m(-s))/2$ this proves
$$
 \boxed{1+s^2 V_m/8\le Q_m(s),\qquad
        s^2 V_m(s)\le32[Q_m(s)-1].}                              \tag{1}
$$
See [Quartet](WardImbalanceQuartet.lean) and [Strong](WardImbalanceStrong.lean). This step even allows asymmetric laws with a nonzero mean.

## 2. Cancel the quadratic without estimating it

Put $\phi=(1+\sqrt5)/2$, $h=\log\phi>0$. The [key arithmetic](WardImbalanceGolden.lean) is $e^{2h}+e^{-2h}=3$. For $s=\pm h$,
$$
 3(e^{2s}-1)+(e^{-4s}-1)=4 .
$$
Indeed $a=e^{2s}$ and $b=e^{-2s}$ have $a+b=3$, $ab=1$, so $b^2=3b-1$. Interchanging the two signs gives the same 4. Therefore
$$
 \mathcal B(A,B,z)=A(e^{2z}-1)+B(e^{-2z}-1),\qquad
 3\mathcal B(A,B,s)+\mathcal B(A,B,-2s)=4(A+B).
$$
The mixed monomial is constant along the whole hyperbola. No estimate of its coefficient is required. Write $W=\operatorname{Re}(A+B)$.

Take two positive masses $m,M$, real $u\ge0$, complex $A,B$, and tolerances $E,D\ge0$. The use below is $u=(m/M)^2$. For the real evaluations assume just
$$
 \left|e^{-u\mathcal B(A,B,s)}F_m(s)\right|\le e^E
           \quad(s=h,-h,2h,-2h).                               \tag{2}
$$
This is [fourRays](WardImbalanceRays.lean). From (2) and [Cancel](WardImbalanceCancel.lean) we have $Q_m(h)\le e^{4uW+4E}$. For an angle $\theta$ use the two inequalities
$$
 \left|e^{-\mathcal B(A,B,\pm i\theta)}F_M(\pm i\theta)\right|
    \le e^D .                                                    \tag{3}
$$
For every real $a$, define $C_M(\theta,a)=\mathbb E_{\pi_M}\cos(\theta(\nu-a)/2)$. Both projected real parts are equal. Either complex modulus bounds their absolute value. Averaging the two upper exponents eliminates the imaginary coefficients, since
$$
 \operatorname{Re}\{\mathcal B(A,B,i\theta)+\mathcal B(A,B,-i\theta)\}
 = -2(1-\cos(2\theta))W .
$$
By [Scalar](WardImbalanceScalar.lean) and [Arc](WardImbalanceArc.lean),
$$
 |C_M(\theta,a)|\le e^{D-d(\theta) W},\qquad
 d(\theta)=1-\cos(2\theta).                                     \tag{4}
$$
No reality assumption on either extracted coefficient has entered. For $\theta=\pi/2$ this gives $c_M^2\le e^{-4W+2D}$ where $c_M=C_M(\pi/2,0)$. If $M=m$, $u=1$, then
$$
 Q_m(h)c_m^2\le e^{4E+2D}.
$$
In particular, with $E=D$ the exponent is exactly $6E$. The real part squared is sufficient even when the actual phase ratio is complex. See [the single-angle alternatives](applications.md).

## 3. An atom at the probe gives a finite witness

Let $n\ge2$, $0<q\le1$, $t>0$ and $2nt\le\pi$. Use (3) at $\theta=kt$ for $1\le k<n$. No other probe evaluations are needed for this direction. Choose any integer $a$ with
$$
 \pi_M(\nu=a)> q+1/n .
$$
For the nonnegative [Fejér kernel](WardImbalanceKernel.lean), before its usual division by $n$, one has
$$
 n^2{\bf1}_{\nu=a}\le\left|\sum_{j=0}^{n-1}e^{ijt(\nu-a)/2}\right|^2
       =\sum_{i,j=0}^{n-1}\cos((i-j)t(\nu-a)/2).
$$
There is no assumption about the kernel away from its peak besides nonnegativity. If every off-diagonal expected cosine were at most $q$, the mean on the right would be at most $n+n^2q$. Thus [Detect](WardImbalanceDetect.lean) supplies a positive off-diagonal response larger than $q$. For $1\le |k|<n$ the [angle bounds](WardImbalanceAngles.lean) give $d(kt)\ge d(t)>0$. Taking the logarithm of the **positive real bound** in (4) yields
$$
 W\le K,\qquad K=\frac{D-\log q}{d(t)} .                          \tag{5}
$$
If $W<0$ the bound holds immediately. There has been no logarithm of a partition or a characteristic function.

Combining (1), (2), (5) gives
$$
 h^2 V_m(h)\le32(e^{4uK+4E}-1).
$$
For $4uK+4E\le1/2$ use $e^x\le1+2x$ on $[0,1/2]$. The finite conclusions of [Window](WardImbalanceWindow.lean) and [Tail](WardImbalanceTail.lean) are
$$
 \boxed{ h^2 V_m\le64(uK+E),\qquad h^2 V_m(h)\le256(uK+E).}         \tag{6}
$$
It suffices that a finite $S$ has $\pi_M(\nu\in S)>|S|(q+1/n)$, since then one atom works. For a probability lower bound $p$ and $1\le|S|\le J$ choose $q=p/(4J)$, $n>4J/p$ and $t=\pi/(2n)$. These choices are independent of cutoff. With $E=O(u)$, $D=O(1)$, (6) follows for all late cutoffs. Applying (2) also at $M$ with $u=1$ and an $O(1)$ tolerance gives the $O(1)$ weighted bound there by the exponential estimate, without the smallness restriction.

## 4. The converse and the exact role of the mass scale

Now use (3) for $m$ at $\pi/2$ with coefficients $uA,uB$ and tolerance $uK_0$. Suppose $V_m\le uV$ and $uV\le1$. From evenness and the [occupation estimate](WardImbalanceLoss.lean),
$$
 1-c_m\le 2\pi_m(\nu\ne0)\le V_m/2.
$$
Therefore $1/2\le c_m\le1$. Since $c_m^2\le e^{-4uW+2uK_0}$, the elementary inequality $1+x\le e^x$ gives
$$
 (1+4uW-2uK_0)c_m^2\le1,\qquad
 4uW\le2uK_0+8(1-c_m).
$$
For $u>0$ this gives $W\le K_0/2+V$ by [Converse](WardImbalanceConverse.lean). Apply (2) at $M$ with $u=1$ and tolerance $F$. Then
$$
 h^2 V_M(h)\le32\left[e^{4(K_0/2+V)+4F}-1\right].
$$
The elementary [second-moment tail bound](WardImbalanceTight.lean) gives $\pi_M(|\nu|\le L)>1/2$ as soon as
$h^2 L^2>64[e^{4(K_0/2+V)+4F}-1]$.
[Return](WardImbalanceReturn.lean) proves this finite implication. Thus the equivalence needs the two indicated supplementary estimates in the reverse direction. The [disk specialization](binding.md) supplies all evaluations under one set of analytic hypotheses.
