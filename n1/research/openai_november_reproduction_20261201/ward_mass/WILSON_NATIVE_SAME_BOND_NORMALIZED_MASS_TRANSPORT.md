# Actual same-spatial-bond normalized Wilson mass transport without a per-field sign assumption

This is a consequence of the independently checked complete same-bond
real-mass orientation result 12bee7aa52b713a8941ecf370f8eadb0f072b57d.
Use even isotropic \(N^4\), \(N\ge36\), full original AP, and any set of
\(K\) genuinely variable temporal levels of one same spatial bond. Here
all *fundamental* exterior links are fixed identity, including the boundary
of the temporal interval if present. This proof does not sum arbitrary
fundamental exterior center lifts of the gauge law; it integrates the
entire SU(2) Haar of each released link, both fundamental signs, and its
complete physical positive Pfaffian. Adjacent released levels have the
actual shared temporal plaquettes, not independent reference draws.

Let \(e_0=(1,0,0,0)\), \(q_t\in S^3\) for the released quaternion links
and use \(q_t=e_0\) on the fixed levels. In this exact geometry subtract
the flat action and put
\[
 S_0=4\sum_{\rm active}(1-q_{0,t})+
          \sum_{\rm incident}(1-q_t\cdot q_{t+1}) .
\]
Every active link has four spatial staples and the incident shared
temporal plaquettes with their correct multiplicity; for a periodic
whole chain the seam is included in the gauge action. With
\(R=\sum_{\rm active}|q_t-e_0|^2\) and \(Q=\sum_{\rm active}|v_t|^2\),
\[
 0\le Q\le R,\qquad 2R\le S_0\le4R.
\]
The lower bound uses just the onsite term. The upper uses
\(1-q_t\cdot q_{t+1}=\tfrac12|q_t-q_{t+1}|^2
\le |q_t-e_0|^2+|q_{t+1}-e_0|^2\) and at most two incident temporal terms
per active variable.

At every real \(m\ge-1/2\) set \(W_m=p(U,m)/p(1,m)>0\). The physical
conditional
\(\nu_m(dU)=Z_m^{-1}e^{-\beta S_0}W_m(U)dH^K\)
keeps the complete original normalization (the free Pfaffian cancels
as a common factor). The true full-mass compressed Green-function
theorem supplies
\[
  e^{-C Q}\le W_m\le e^{C Q},\qquad
  |\partial_m\log W_m|\le C Q
\]
uniformly in \(N,K,m\). Since a single unit \(S^3\) quaternion has ball
volume proportional to the cube of its small chord radius, its exact
Gaussian chord integral satisfies
\(c b^{-3/2}\le\int e^{-b|q-e_0|^2}dH(q)\le C_1 b^{-3/2}\) for all
\(b\ge1\), by radial integration and the true cap lower bound.
Consequently, for fixed \(s\in(0,1)\) and \(\beta\ge C+1\),
\[
 E_{\nu_m}e^{s\beta Q}
 \le
   \frac{\prod_t\int e^{-[(2-s)\beta-C]|q-e_0|^2}\,dH}
        {\prod_t\int e^{-(4\beta+C)|q-e_0|^2}\,dH}
 \le C_s^K .
\]
This is a ratio-of-complete-normalizers inequality, not a truncation to
a fine chart. It gives \(E_{\nu_m} Q\le C K/\beta\) uniformly in the
real mass range. Differentiating the actual normalized law yields
\[
 \partial_m E_{\nu_m} F_m
    =E_{\nu_m}\partial_m F_m
        +\operatorname{Cov}_{\nu_m}(F_m,\partial_m\log W_m).
\]
Hence for bounded \(F_m\) the absolute score term is at most
\(C K\|F_m\|_\infty/\beta\). In particular for real \(m,m'\ge-1/2\),
\[
 d_{\rm TV}(\nu_m,\nu_{m'})
 \le \min(1,C |m-m'|K/\beta).
\]
An exact finite constant in this inequality does not require a positive
absolute contrast score such as \(A\), nor drop the full raw Pf in
either measure. It is uniform for \(K=O(\log N)\) with \(\beta=4\log N\),
and gives the correctly extensive error if all \(N\) same-bond links
are released. It does not supply a lower bound on the propagated
current or a signed Ward error relative to its very small physical
wedge, and confers no ambient mass tuning or score credit.

