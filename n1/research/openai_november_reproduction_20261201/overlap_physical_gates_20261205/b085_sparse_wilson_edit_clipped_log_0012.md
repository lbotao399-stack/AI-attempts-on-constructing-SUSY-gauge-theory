# B08.5: sparse physical Wilson edits and the clipped log contrast

Dec 11 00:12 UTC. Original overlap and link edits, uniform
admissible Wilson-sign gap. A deterministic high-band oscillation
bound; the removed genuine soft tail is kept explicit.

Let H,H' be the actual Hermitian Wilson kernels before and after
editing k links in the original strict collar. Let E=H'-H.
Then rank(E)=r<=Ck and ||E||_1<=C sum_e delta_e, where delta_e is
the actual chord edit. Each Wilson link term has fixed spin/color
rank, and summing its trace norm gives the latter bound. Choose a
common bound c for ||H||,||H'||, and a common strict gap g>0.
In standardized variables the exact sign has the convergent
series
    sign H = (H/c) sum_{j>=0} u_j (I-H²/c²)^j,
    u_j=binom(2j,j)/4^j,
with rho=1-(g/c)²<1. Use p_L for its polynomial through j=L.
There are **two useful controls for the true difference**:

1. rank(p_L(H')-p_L(H)) <= (2L+1) r. For monomials, telescope
   H'^m-H^m=sum_{a+b=m-1} H'^a E H^b. All ranges of the polynomial
   difference lie in span_{a=0}^{2L} H'^a ran(E), rather than
   requiring a separate rank charge for each monomial.
2. The difference of the tails has trace norm
       ||(sign-p_L)(H')-(sign-p_L)(H)||_1
          <= C (L+1) rho^L ||E||_1.
   Indeed both X=I-H²/c² and X' are contractions by rho,
   ||X'-X||_1 <= (2/c)||E||_1, and
   ||X'^j-X^j||_1<=j rho^{j-1}||X'-X||_1. Multiply by H/c
   and sum (u_j<=1). This is a difference estimate, not a
   difference of two volume-scaled trace error bounds.

The normalized Hermitian overlap A=gamma5 D=(gamma5+sign H)/2
therefore has A'=A+K+T with Hermitian K of rank <=(2L+1)r and
||T||_1<=C(L+1)rho^L||E||_1, for actual finite link edits.
For any bounded-variation Lipschitz scalar f on a common real
interval covering A,A+K,A' (or defined on all R),

    |Tr f(A')-Tr f(A)|
      <= (2L+1) r TV(f)
         + C (L+1) rho^L ||E||_1 Lip(f).

The first term uses the rank spectral-CDF inequality and
Stieltjes integration; the second uses ordered Hermitian
eigenvalue trace-norm variation. Neither requires a cutoff gap
of A or regularity cut on the true link measure.

For the genuine absolute Majorana 0/b log Pfaffian contrast, set
    h_b(x) = 1/4 log(x²/[b²+(1-b²)x²]) for x!=0,
    f_{tau,b}(x) = h_b(max(|x|,tau)).
The factor 1/4 is the Majorana normalization with A²=D*D. The real
even clipped f has Lip <=1/(2tau) and
TV <= (1/2) log(1+b²/((1-b²)tau²)), using the global interval.
Taking L=O(1+log(1/tau)) with a sufficiently large constant
makes the second term O(||E||_1), with no volume factor. Thus
the true same-history clipped trace oscillation for k links is
at most
    C k(1+log(1/tau)) log(1+b²/((1-b²)tau²))
      + C sum_e delta_e.
At a polynomial physical clipping threshold this costs only
polylogarithmically per edited link. Note that this is not a
signed expectation bound; it is an input for density-side
oscillation under paired conditional link edits.

For an invertible A the missing actual term is exactly
sum_{|a_i|<tau}(h_b(a_i)-h_b(tau)), not a term to be dropped.
For components with protected zeros use the same generic-nullity
subtraction and pseudo-log convention on both fields before
taking the limit; the protected zero part of the regularized
component contrast is a constant, whereas new or deeply varying
nonzero modes still require the native tail. The true source
must likewise be carried separately in marked work. No original
low-tail estimate or gate closure is claimed.
