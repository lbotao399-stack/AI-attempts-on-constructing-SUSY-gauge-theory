# Local electric spin tail for the complete coherent kinetic term

Work with the original Gauss-physical AP transfer \(T=MKM\) and
kinetic-centered positive \(X=K^{1/2}M^2K^{1/2}\), as in
[native collar spin tails](NATIVE_KINETIC_COLLAR_SPIN_TAIL.md).
Normalize each temporal Wilson convolution to have constant
eigenvalue one, put \(K=\prod_e K_e\), and set \(h_e=-\log K_e\).
We assume the original signed vacuum comparison \(Z_{\rm abs}/Z=O(1)\)
on the signed microscopic interval \(m\ge-d_0(\beta)/2\), or \(m\ge0\)
in the bare cap where the original Pfaffian is nonnegative.
The fixed negative endpoint is not covered.

By the exact canonical polar relation, the local exponential moment
is the original positive transfer trace with just one weakened
electric kernel:
\[
 \omega_X(e^{h_e/2})
 =Z^{-1}\operatorname{Tr}_{\rm phys}
        T^{N-1}M K_{\bar e}K_e^{1/2}M .
\]
Indeed wedge the form \(K_e^{-1/2}\) between \(X^{1/2}\)'s and
intertwine by the original polar unitary. First work on spectral
cores and use an increasing form limit. The Bessel lower bound
\(h_\ell\ge c\ell\log(1+\ell/\beta)\) for large degree \(\ell\)
shows for a fixed \(0<r<1\) that
\(k_\ell^{1/2}\le e^{C\beta}r^\ell\): split at a sufficiently
large constant times \(\beta\), and use \(k_\ell\le1\) below.
On each link, the central SU(2) Poisson convolution has eigenvalues
\(r^\ell\), with nonnegative bounded kernel
\[
 P_r(\theta)=\sum_{\ell\ge0}(\ell+1)r^\ell\chi_\ell(\theta)
           =\frac{1-r^2}{(1-2r\cos\theta+r^2)^2}.
\]
The kinetic operator comparison is spectral and uses no claim
that the *square root* of the Wilson kernel is pointwise positive.
Use the Poisson convolution as an operator upper bound in the trace.

In the exact temporal-gauge AP gluing of this upper trace,
\(P_r\) replaces just one pure temporal plaquette kernel;
all Grassmann gluing and the original Majorana Pfaffian are
unchanged. The Gauss projection is unchanged because the replacement
is central. The normalized Wilson kernel is bounded below by
\(e^{-2\beta}\) on the physical link sphere, hence pointwise
\(P_r\le C_r e^{2\beta}K_e\) as kernels. Taking the absolute integrand
once gives
\(\omega_X(e^{h_e/2})\le e^{C'\beta}Z_{\rm abs}/Z\).
This is an original normalized result, with the absolute ratio
used only as an upper estimate.

The original per-link first energy moment is \(O(1)\) by
[the native normalized trial](NATIVE_KINETIC_COLLAR_SPIN_TAIL.md).
Write \(F_e=(1+\ell_e)/\beta\). On \(\ell_e\le L\beta\) for a
fixed large \(L\), \(F_e^2\le C_L(1+h_e)/\beta\), and all fixed
higher powers there cost only an \(L\)-dependent constant.
For \(\ell_e>L\beta\) the local exponential moment and the
Bessel lower bound give \(P(\ell_e\ge j)\le Ce^{-cj}\)
after increasing \(L\). Thus
\[
 \omega_X(F_e^{2q})\le C_q/\beta,\qquad q\ge1\text{ fixed}.
\]

For the original coherent sum of bounded local odd one-link
adjoint marks, let \(R_e=K^{-1/2}[K,C_e]K^{-1/2}\) in the
kinetic frame. Assume the fixed incidence and active-link
support conditions of the [coherent low-spin calculation](NATIVE_AVERAGED_ELECTRIC_MOMENTS.md).
The exact width-two spin transition and Bessel ratios give
\(R_e^\dagger R_e,R_e R_e^\dagger\preceq C F_e^2\):
for low and high degrees the relative difference of the
square-root adjacent eigenvalue ratios is bounded by
\(C(1+\ell_e)/\beta\), and degrees shift only by two.
Require \([C_e,K_f]=0\) and no shift on \(f\ne e\); an ordinary
spectator link multiplication usually violates this and is not
admissible here. All intersections of fixed gauge and CAR support
count in the finite overlap. A genuine multilink clover is not
reduced to this class by ignoring its spectator shifts.
Then graded locality and bounded overlap give for
\(R=V^{-1/2}\sum_e R_e\) both squared forms bounded by
\(C A\), \(A=V^{-1}\sum_e F_e^2\), on their common core.
Jensen gives \(\omega_X(A^q)=O_q(\beta^{-1})\) for \(q\ge1\)
and concavity handles powers below one. Applying the
two-sided sandwich interpolation of
[coherent source tails](COHERENT_BOUNDED_SOURCE_TAIL.md)
now gives
\[
 Z^{-1}\|X^aR X^b\|_1
 \le C_\delta\beta^{-\min(1/2,\,2\min(a,b)/N)}
\]
on macroscopic arcs \(a+b=N\), in particular \(O(\beta^{-1/2})\)
at the original \(N/3+O(1)\) clocks. One may first truncate each
\(R_e\) in its own degree. The form bounds are uniform and the
high-degree tail under \(X\) is integrable as shown above,
allowing the same trace-ideal estimates for the limiting forms.
This does not require a bounded unweighted relative commutator.
It gives the isolated full coherent kinetic term within this
native mark class and signed microscopic mass domain. It does
not identify the full physical Ward source with this class,
extend it to \(m=-1/2592\), or provide a signed lower.

For the *isolated relative high complement* take \(J=L\beta\) with
\(L\) a sufficiently large fixed constant. The two end degrees of
\(R_e-P_eR_eP_e\) then exceed \(J-2\), by the exact width-two band.
Its two squared forms are bounded by
\(C F_e^2 1_{\ell_e>J-2}\).
The original local exponential moment makes every fixed averaged
power of this high form at most \(C_q e^{-c\beta}\).
The same interpolation therefore gives an exponentially small
in \(\beta\) normalized isolated high relative complement
\(C_\delta e^{-c_\delta\beta}\) on both original unequal arcs.
It holds only within the same one-active-link odd class and
mass scope; it does not follow from global electric moments alone.
