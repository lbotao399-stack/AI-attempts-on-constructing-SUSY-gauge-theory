# B08.5: rare-shell bound for a localized physical inverse trace-log

Dec 11 00:42 UTC. Actual original overlap spectrum and original
marked compression. This is a sufficient condition for the
remaining ultrasoft centered-log term, not evidence the condition
holds under the native measure.

Let A be the normalized Hermitian overlap anchor. On a component
with protected nullity, use inv_+|A|, the inverse of |A| off its
kernel and zero on its kernel; a distinct kernel metric or a
saturated protected mark is not included in this formula.
Let W map the actual finite source/patch domain of dimension d
into the physical space, and let c>=0 be a genuine chart radius
factor. For 0<u<=1 let P_l be the spectral projector of |A|
for bin (u 2^{-l-1},u 2^{-l}], l>=0. Use the actual positive Grams
G_l=W*P_l W, not a proxy soft mode count. Define
p_l=Pr{G_l != 0}, t_l=E Tr G_l under the original positive law
that appears in the intended bound (or actual normalized density
variation if the target uses a signed density differentiated
on the same chart).

The exact comparison is

    E log det(I + c W* inv_+|A| 1_{(0,u]}(|A|) W)
      <= sum_l p_l d log(1 + 2^{l+1} c t_l/(u p_l d)),

with zero convention when p_l=0. The law and W are not changed
in using p_l,t_l. For a signed compression W*A^+W the same
right-hand side bounds E sum_j log(1+c sigma_j) on the soft part,
with an extra factor 2: its order lies between ± the positive
compression, so the min–max bound applies separately to its
positive and negative eigenvalues.

Proof. On each actual field the inverse in the bin is bounded
by 2^{l+1}/u. For positive S,T,
    det(I+S+T) <= det(I+S) det(I+T)
by factoring I+S, using Sylvester's determinant identity and
the contraction (I+S)^-1<=I. Iterate it over bins. For the single
bin apply the arithmetic/geometric mean to the d eigenvalues
and apply Jensen only on the event the actual Gram is nonzero.
Tonelli then gives the displayed bound at arbitrary rank.

For event definitions it is useful to split G_l by a threshold:
define E_l={Tr G_l> a_l} for a_l>0 and sum instead
    d log(1 + 2^{l+1} c a_l/(u d))
    + Pr(E_l)d log(1 + 2^{l+1} c E[1_E_l Tr G_l]/
                                     (u Pr(E_l)d)).
The first term is only the small-Gram contribution; the true
event now detects effective source overlap rather than exact
zero. This version matters for exponentially localized
nonvanishing tails. More generally the first term is bounded by
2^{l+1} c E[1_not_E_l Tr G_l]/u if that is sharper. Similarly
one may use a genuine separate bin rank in place of d.
For a native event proved rare with p_l decaying geometrically,
the rare-event term can be summable even when its bare inverse
moment is not. The small-Gram part must still be summable.

Warning about a tempting shortcut: integrating the *diagonal
local spectral log* need not bound the log of the compressed
inverse. With a unit leg having squared overlap epsilon with a
soft eigenvalue epsilon² and overlap 1-epsilon with eigenvalue
1, the first diagonal quantity epsilon log(1+epsilon^-2) is
o(1) but the soft compressed log log(1+epsilon^-1) diverges.
This is an algebraic comparison obstruction, not a claim of
native prevalence. Thus a local spectral-count moment alone
cannot generally replace the source-Gram per-bin supplier.

What still needs proof: actual tail supplier at and below the
resolved polynomial scales with native paired-chart prevalence
and real transported source, plus protected-sector weights.
The displayed inequalities alone do not close a gate or score.
