# Weighted p/r radial receiver on the genuine large quiet complement

Use original AP N6 beta8 and bare m=0, actual source and original
relative Pf. The genuine exterior Q=U0(0,0,0,1) is integrated on
all SU(2) outside physical chord .001. Original w remains the
true color3 Cayley 2.5e-7. x's angle is on the positive or negative
color3 axis at the original *middle* radial Gauss node; these are
two separately replayed physical anchors. They form an explicit
50:50 anchor law, not the full Haar measure of x. For each, p and
r both range across the true chord-.002 radial distributions, on
the matched two-point ±color1 angular controls only. Do not call
this a complete r sphere, entire p angular Haar, or ambient sign.

The actual Wilson factors reduce to the *known* one-link radial
weights because no p/r/x/Q or q pair shares a face in this frozen
array and the other links are I. This does not factorize the Pf
or signed source. The c3 color half-turn fixes w and the axial x,
transforms r→r^-1 and p→p^-1 and permutes the quiet icosahedral
node set, preserving the true Haar integral. With the exact
r inversion average, p is even under vector flip. Under central
p→-p (quaternion antipode) the fermion operator sees the same
adjoint p but the genuine B0 linear p factor reverses sign;
the remaining numerator C has no p incidence. Hence the p radial
polynomial is sin²(p) cos(p) times affine in cos²(p); the original
positive p_moments support a one-node NUMERATOR integration. It
cannot evaluate the p-integrated denominator. r inversion removes
odd source components and r's literal cofactor and clover degree
is <=5 in quaternion coordinates, so the original 3-node rule
is exact radially. Direct cofactor solves use the same real Pf
phase at full x/Q throughout (four-site .31 guard).

We reuse one interval elimination of the 32x32 p/r/q/x block per
anchor and update native Q by an exact Schur matrix of size eight:
Y0=K0^-1 B0, V=K0^-1 K0q,
Sq=Kqq-Kq0 V, X=Sq^-1(Bq-Kq0 Y0), Y=Y0-V X.
For every Q, evaluate the actual observed source on both corrections;
no factorization of N/D, no dropping source/Pf correlation. The Pf
factor is Pf0 sqrt(det Sq). Before evaluating new anchors, three
distinct nontrivial (different radial/angular) atoms were checked
against archived full 40x40 directed N and D; all overlap.

For each r case evaluate the entire real .001 inner cap and full
quiet Haar before exact subtraction (old Wilson cap full-mass fraction
~8.914629685e-8). Absolute costs: 6 anchored r branches x 72 quiet
nodes per x orientation, i.e. 432 genuinely evaluated per x; two
independent CPU processes, no GPU. The same denominator is rigorously
positive and <137 in original common positive scale even after p
radial integration, from rank16 x/Q endpoint bundle <.31,
global Woodbury <=2+8/(1-2*.31), then rank24 p/r/q max defect .004002.
The diagnostic D_at_pstar is not used for a ratio. Real repair H/Wmark
>4900 is unchanged. This is m=0 only.

Replay in native/ with Mac miniconda Python:
  "$HOME/miniconda3/bin/python" -W error e07_kl_wide_x_macro_q8_pr.py 1
  "$HOME/miniconda3/bin/python" -W error e07_kl_wide_x_macro_q8_pr.py -1
  "$HOME/miniconda3/bin/python" -W error e07_kl_wide_x_macro_q8_pr_join.py

Sharper original denominator: a separate true 10-endpoint norm replay
finds free compressed norm <.476 and strong x/Q restricted norm <.31.
First apply full x/Q then only the small .004002 disjoint edits on
the 10-endpoint compressed resolvent. The physical p change from p*
to any radial p (either color1 orientation) has deltaD<=.008 on a
rank-8 support. The Pf log ratio is <.054484. The p Wilson weight
has already been included in the exact normalized radial law and is
not dropped. Averaging gives 0.92 < D_integrated < 1.04 from the true
D_at_pstar tape through this uniform multiplier. This is a bound on
the actual p-integrated denominator, not using D_at_pstar as equality.
  "$HOME/miniconda3/bin/python" -W error e07_kl_wide_x_macro_q8_trueD.py

All 864 directed new atoms completed. Raw x-minus >9.0367401928386e-17;
raw x-plus >9.0382082915027e-17. Equal native anchor weighting
gives raw >9.0374742421706e-17 and original repaired N/D
>4.2580407487150e-13, rigorously with the integrated D upper 1.04.
Each individual x direction is strictly positive. The exact r
inversion reconciles individual terms of magnitude up to 1.84e-8,
rather than an assumption of positivity at each atom.

For the next receiver, independent 24-port precontraction of G0 and
the complex observed-source response has now passed three further
directed archived 40x40 overlaps. Measured setup 6.78 s, 3 atoms
0.0563 s on the same Mac single process, versus ~50 s/72 nodes in the
already finished first exact cache implementation. This timing is
a pilot, not a claimed full six-anchor production replay. It makes
further true x axial radial Gauss anchors practical.
  "$HOME/miniconda3/bin/python" -W error e07_kl_wide_x_macro_q8_precontract_check.py
