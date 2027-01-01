# The bare scale of a signed contact

[Guide](README.md) · [Thermal theorem](THERMALFIELD.md) · [Finite algebra](CONTACTS.md) · [Strong limits](DIAGONAL.md) · [Subtractions](SUBTRACTION.md) · [Audit](VERIFY.md)

Use the literal field labels $(F_{ij}\lambda_0,F_{ij}\lambda_1)$ with
$i\ne j$ in the article's Pauli and spin conventions. Keep scalar mixing
$Z=z\,1$ with $z$ complex. For $V=N^4$, $N\ge2$, a fixed article cutoff
and $\log\beta\le RV$ with $R\ge0$ fixed, the following hold for
all sufficiently large $\beta$.

* The positive expectation $d_{ij}(x)$ of the plaquette energy
  $1-(\operatorname{Re}P_{00})^2$ satisfies
  $c_-\le\beta d_{ij}(x)\le c_+$ uniformly in $x,i,j,N,\beta$,
  with $0<c_-,c_+<\infty$. No index hypothesis is needed here.
* On the mod-four index window, the **normalized signed Berezin
  expectation** of the coincident pair equals that real number.
  The expectation is independent of $x$. The coefficient of
  the diagonal Riemann sum in the literal two-point function is
  $A=z^2 a^4 d_{ij}(0)$ and obeys
  \[
      c_- D\le |A|\le c_+ D,\qquad D=|z|^2a^4/\beta .
  \]
  The coefficient itself uses a square, with no conjugation.

The first claim follows from the [thermal bounds](THERMALFIELD.md)
because $s=\|P-1\|_{\rm op}^2$ gives
$1-(\operatorname{Re}P_{00})^2=(1-s/4)s$ and $s\le10^{-6}$ on the
Wilson support. The proof keeps the lower factor $1-10^{-6}/4$.
The second uses the [zero-mode-safe contraction](CONTACTS.md)
and [exact diagonal formula](DIAGONAL.md).
See [`measured_sandwich`](ChargeLimit/Plaquettes/Energy.lean),
[`Thermal.contact` and `Thermal.signed`](ChargeLimit/Plaquettes/Signed.lean)
and [`Thermal.amplitude`](ChargeLimit/Plaquettes/Amplitude.lean).

## Consequences on joint Schwartz tests

Let $a>0$ eventually, $a\to0$, $Na\to\infty$, $\beta\to\infty$
with the same cutoff and with the index and growth conditions eventually.
These are the hypotheses in [`Path`](ChargeLimit/Plaquettes/Rate.lean).
The following criteria use only $a,N,\beta,z$ once this regime is known.

1. On any nontrivial such filter the literal channel tends to zero
   in the strong dual **if and only if** $D\to0$.
   [`Path.vanish`](ChargeLimit/Plaquettes/Rate.lean) uses the fixed
   compact probe to obtain the necessary direction.
2. If $D\to+\infty$, the absolute value tends to infinity on
   **every** fixed joint Schwartz test $f$ with
   $\Delta(f)=\int_{\mathbb R^4} f(x,x)\,dx\ne0$, by
   [`Path.diverge`](ChargeLimit/Plaquettes/Divergence.lean).
3. On a sequence, some scalar counterterm $B_n\Delta$ makes the
   answers Cauchy on every joint test exactly when
   \[
      D_n a_n^m\longrightarrow0,\qquad
      D_n (2/(N_na_n))^j\longrightarrow0
   \]
   for some nonnegative integers $m,j$. In that case $B_n=A_n$
   gives a zero strong limit. The proof transfers both directions of
   [the necessity theorem](SUBTRACTION.md) by the same positive bounds,
   including arbitrary positive weights.
   See [`admits` and `Path.subtract`](ChargeLimit/Plaquettes/Moderation.lean).

These criteria do not decide convergence at a nonzero finite scale
without control of the phase and the remaining real profile.

## A common normalization before passing to a subsequence

Set $z_n=\sqrt{\beta_n}/a_n^2$. For all sufficiently large $n$ the
amplitudes are then precisely $\beta_n d_{ij}(0)$. One subsequence
works simultaneously for **all twelve ordered pairs** of distinct
axes. The joint-test distributions converge strongly to
$u_{ij}\Delta$ with $u_{ij}>0$. The limits here are subsequential.
This argument takes compactness of a finite product of real intervals,
with no fitting of $z_n$ to a measured integral.
See [`profile_eq`](ChargeLimit/Plaquettes/Critical.lean)
and [`simultaneous`](ChargeLimit/Plaquettes/Subsequence.lean).

For **any** prescribed positive spacings tending to zero and couplings
tending to infinity, [`supply`](ChargeLimit/Plaquettes/Supply.lean)
supplies such a path. One may take the protected periods just above
physical lengths $n+a_n\max(0,\log\beta_n)$, so
$\log\beta_n<N_n\le N_n^4$. The cutoff is fixed.
[`physical`](ChargeLimit/Plaquettes/EndPoint.lean) packages the
conclusion for the article's finite functionals with graded mixing,
nonzero vacuum at every step and the mod-four window at every period.
On strictly time-ordered tests **each of these channels vanishes at
every step**, since all diagonal samples vanish. This remains a
contact calculation. It supplies neither nonzero separated
correlators nor the interacting sectors required by the full
[construction](CONSTRUCTION.md).
