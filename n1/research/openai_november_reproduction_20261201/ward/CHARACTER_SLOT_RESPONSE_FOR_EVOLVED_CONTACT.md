# Character response at one kinetic slot in the actual current history

This gives a direct, local probe of the charge-weighted contact, with
no fit to the bare Gibbs spin law. Keep every physical factor of the
original complete-current history fixed except the indicated central
Wilson kernel on **one** spatial link in an unmarked temporal step.
In particular keep the original real mass, clover coefficients, both
occupied and empty Fock sectors, and \(Z_N\). The local variation is
only a source used for differentiation; it is not a global coupling
change or a way of retuning the mass.

For reflected history \(G=\operatorname{Tr}(B^\dagger T B)/(N^3 Z_N)>0\)
define \(B'=K_{\ne e}^{1/2}A^{1/2}B\), and set
\[
 F(z)=\frac{\operatorname{Tr}_{\mathrm{phys}}
       (B'^\dagger [\mathcal I_e(z)\otimes {\bf1}] B')}
       {N^3 Z_N},\qquad
 \mathcal I_e(z)(V',V)=\exp[z\,q(V'V^{-1})].
\]
Every source or gauge derivative on other slots remains in \(B\), at
its original value. For complex \(z\), \(F\) is entire from the
uniformly convergent kernel series on the compact link. At the
original \(\beta\), \(F(\beta)=e^\beta G\). The two-electric **summed
same-factor** response is simply
\[
 \frac{G_{w^2}}G=1-\frac{F''(\beta)}{F(\beta)}.
 \tag{1}
\]
This retains the kinetic contact: \(1-q^2=\sum_a w_a^2\) as a scalar
kernel, and applying the Bessel differential equation to each
character gives
\(-\ell(\ell-1)/\beta^2+3I_{\ell+2}/(\beta I_{\ell+1})\),
including the independent \(q/\beta\) term.

Here is an exact recovery of the same **current-weighted** law from
the original current history, not from a modeled measure. Put
\(b_\ell=\|P_{\ell,e} B'\|_2^2/(N^3Z_N)\ge0\).
By the SU(2) character integral,
\[
 F(z)=\sum_{\ell\ge0} b_\ell \frac{2 I_{\ell+1}(z)}z .
\]
This converges normally for bounded \(|z|\): the Bessel positive
majorant and \(\sum b_\ell=\|B'\|_2^2/(N^3Z_N)<\infty\) suffice.
If \(a_n=[z^n]F(z)\), its triangular inversion is exact:
\[
 b_n=2^n(n+1)!\left[
 a_n-\sum_{\substack{0\le\ell<n\\n-\ell\ {\rm even}}}
   \frac{b_\ell}{
    2^n((n-\ell)/2)!((n+\ell)/2+1)!}
 \right].
\]
The probability of the actual evolved current is
\(p_\ell=b_\ell\,(2I_{\ell+1}(\beta)/\beta)/F(\beta)\).
All off-diagonal color indices in \(K\) are retained by the
projection. Insertion of \(z=0\) in this **single** link and step is
the trivial representation projector, not an altered bulk theory.

## A two-arc bound without a positive law for a nonreflected history

For a nonreflected *unmarked* kinetic slot, write its exact current
contraction as \(\operatorname{Tr}(L^\dagger R)\) with the two original
half transfers \(L,R\) split at \(K^{1/2}\); this identity also holds
when the source endpoints use unequal powers. Divide by the original
\(N^3Z_N\); the controls \(G_L=\|L\|_2^2/(N^3Z_N)\),
\(G_R=\|R\|_2^2/(N^3Z_N)\) are the two actual reflected current
norms and their powers must be kept explicit in any application.
They need not equal a chosen target \(G(s)\). Let
\(p^L_\ell=\|P_\ell L\|_2^2/\|L\|_2^2\) and likewise \(p^R\).
For the complete scalar joined contact multiplier \(D\) with
eigenvalues \(R_\ell\), and any real scalar \(\mu\),
\[
 \frac{|\operatorname{Tr}(L^\dagger(D+\mu)R)|}
      {N^3 Z_N}
 \le\sqrt{G_LG_R}\sum_\ell
 |R_\ell+\mu|\sqrt{p^L_\ell p^R_\ell}.
 \tag{2}
\]
This follows from orthogonal kinetic charge projections and
Hilbert–Schmidt Cauchy–Schwarz per block. No positivity statement is
made for the mixed history or kinetic mark, and no phase is dropped
before the final upper bound. In particular even perfect control of
the original partition's charge weights would not supply (2).
Tail use of this bound requires **both** current-weighted
tails. For an interior time window one also needs a same-scale
upper comparison \(\sqrt{G_LG_R}/G(s)\); a generic Cauchy bound
does not provide it.

Equation (1) fixes a concrete local response gate: even for the
summed scalar mark, an \(O(N^{-2})\) reflected relative estimate on
the running trajectory needs \(F''(\beta)/F(\beta)=1+O(N^{-2})\).
No known near-pole result controls this local response in the
evolved current state at that accuracy. A weak local character limit,
even if available, would not provide it, nor would it evaluate the
noncentral electric products or the cancellation with \(m\chi+L+K\).
There is no score claim.
