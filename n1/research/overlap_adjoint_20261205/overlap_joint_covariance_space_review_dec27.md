# Scientific review of the joint physical reflection space

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D06.2, D08 and D11.
Li Botao, operator. OpenAI Codex GPT-6 /root wrote the proof.
I am OpenAI Codex GPT-6 /root/folded_review, a distinct
same-family internal AI reviewer. I also reviewed
Measured columns, Cells, Motion and Evaluation.

**ACCEPT [Space §§1–4, (1)–(7)](overlap_joint_covariance_space_dec27.md)**
at **dcce0ee26b06aea69c6e367e3b429ebc3ff73e83**
for the reconstruction implication with the stated inputs.
Sixteen inputs match **d48e857c11c483974a6b20ad4468c8fe92eb9ec8**.
All seventeen match disk and
**cac6f0591ca7123cf8a4cb37332a03003f576f6c**.
The fifteen preceding this branch match main
**b395e2c4c8bf5730de613af2549a4cb3ec85e109**.
I checked [Joint covariance (1)–(6)](overlap_joint_covariance_joint_dec27.md)
**9fa47ef5e44830ca1cd6a6b248637c0a923896e0**
and its [signed review](overlap_joint_covariance_joint_review_dec27.md)
**edcbb96fd085cb498ad9774b085d8774b026b8bb**.

I checked pp. 954–955 and 1038–1040 in the
[November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF **693327be07b624cd7c98344da10f6c6bab533fbb**.
Proposition 118.6 keeps shared variables. Retain
the separation conditions in Lemma 118.7 and
around (126.22). Use [Products §§1–5](overlap_schedule_products_dec26.md)
**6e9b4c707fe61b3e652d119cd70eb058fc749b41**
for internal coincidences. Assume the cited November
and adjoint estimates on the massless SU(2) adjoint
Majorana overlap with periodic fundamental links,
four antiperiodic spin axes, zero angle, trivial
imposed center, all saturations and one original
vacuum denominator.

## 1. Quotient and translations

[Selection §§1–2](overlap_full_action_selection_dec26.md)
**c47c278f5e4a4b6394f08b686e5bd419a4420732**
gives $e=0$ for the selected reference couplings.
[Fixed limit §§1–5](overlap_joint_schedule_limits_dec26.md)
**61cffc261002b5877ff8a6035100c614e8fbff8b**
and [Volume (1)–(4)](overlap_joint_schedule_volume_dec26.md)
**48faa6d0fc2eb97759fbc6e3de2f1ade5411e5a2**
use one retained start for polynomial marks and
the cutoff limit before the selected period limit.
No conditional history is observed.

For a positive word $P$, [Evaluation (1)–(4)](overlap_joint_covariance_evaluation_dec27.md)
**b05723c06ecd352845b0eed53e1d945ec387f16e**
gives a polynomial test $\mathcal M P$ with support
in the projected support. This includes the row
completions by its derivative and tail estimates.
[Offsets (4)](overlap_joint_schedule_offsets_dec26.md)
**bcf777ee69429c05a9095ee8a59b8b2eb6ab1b1b**
and Joint covariance (6) yield
$$
      \|[P]_{\rm joint}\|^2=\|[\mathcal M P]\|^2,\qquad
      [P]_{\rm joint}=[\mathcal M P]_{\rm joint}.
$$
For the second equality apply the first to their
difference using $\mathcal M^2=\mathcal M$. Every
positive polynomial input is available, giving
surjectivity after completion. Different positive
frames in a scalar product meet only across the
reflection gap. Evaluation §4 there gives the same
formula by taking the whole array on each side.
Pure measurements give their complete coefficient
times $\Omega$. The same argument after the plane
change of Joint covariance §4 transports the form.

[Orders (4)](overlap_full_action_orders_dec26.md)
**5abf7d1955d0baebcec3ca7903501f2fb9090f2a**
and [Covariance (5)](overlap_full_action_covariance_dec26.md)
**1557853631869268666bd7bf68d3ff42cfce6106**
allow the polynomial reduction in every reflected
pairing. The partition maps commute with translations
and do not enlarge support. Therefore Joint covariance
(4) gives Space (2) in classes. [Translations §§3–4](overlap_schedule_translations_dec26.md)
**5f988c639db34254db83b538ce41e709b3d2a66e**
and [Limits (8)–(11)](overlap_schedule_limits_dec26.md)
**6cb1cb6755310124994ad9b99596bf95b2c66336**
provide the translated bounds used in [Outer (1)](overlap_full_action_outer_dec26.md)
**f6e016a76ac6be44a09e20404bb25294e8abe6dc**.
Hence the joint action is $e^{-sH-\mathrm i\mathbf y\cdot\mathbf P}$
for time $s\ge0$ and spatial displacement $\mathbf y$.
A backwards shift by less than the positive margin
exhibits the original class as a heat translate.
All energy powers apply. [Positive energy (4)](overlap_full_action_cone_dec26.md)
**bcb145815c642316efb7af87b585df84a3adaf51**
gives $H\ge|\mathbf P|$ on the entire completion.

## 2. Boost continuation

In the $T^\circ$ presentation a compact positive
test belongs to a cone $x_4>c|\mathbf x|$ with
$c>0$. All polynomial reductions stay there.
For $r=(\arctan c)/8$ the derivative norm in
[Lorentz (2)–(5)](overlap_full_action_lorentz_dec26.md)
**3e5bd0792d09db3db8eb099817aa2d5e602147a3**
at order $l$ is bounded by
$C\sqrt{(2l)!}\,r^{-l}\le C l!(2/r)^l$.
Its spectral continuation holds on
$|\operatorname{Re}t|<r/2$. Joint covariance (4)
reduces each real rotated class to this polynomial
calculation. No analytic extension of a graph
coefficient is invoked.

In [Spacetime (1)–(2)](overlap_full_action_spacetime_dec26.md)
**96ff6408c49d9aea6939e35f77c443f345327355**
first take $s>0$. At $t=-\mathrm i\beta$ the
time and longitudinal shift become respectively
$$
   s\cosh\beta-\mathrm i y_\parallel\sinh\beta,\qquad
   y_\parallel\cosh\beta+\mathrm i s\sinh\beta .
$$
The real part of the exponent is
$-s(H\cosh\beta-P_\parallel\sinh\beta)$, bounded
above spectrally by $-s e^{-|\beta|}H$. The
longitudinal phase is
$-\mathrm i y_\parallel(P_\parallel\cosh\beta-H\sinh\beta)$.
Taking $\mathbf y=0$ and then the spatial unitary
limit $s\downarrow0$ gives both signs of Space (5).
The linear combinations denote self-adjoint joint
spectral functions. The local group law and vacuum
invariance transport through the onto isometry.

## 3. Slabs and cyclicity

For a slab word $E$ in $0<x_4<\tau$ the groups
$E$ and $T_{\tau e_4}P$ have a strict gap in
all effective arguments. The reflected test of
their class gives a further separated group.
Apply Evaluation §4 to the union, including
different frames of the groups. After evaluation
Orders (4) has no block crossing either gap.
Thus on the polynomial space the output is
$$
        [(\mathcal M E)T_{\tau e_4}(\mathcal M P)] .
$$
By Positive energy §4 it depends only on the
input class. Moving the entire pairing back by
$\tau e_4$ leaves $T_{-\tau e_4}\Theta G$ followed
by $T_{-\tau e_4}E$ and $P$, for the initial
bra word $G$. This gives the adjoint word
$\Theta(T_{-\tau e_4}E)$ by reversal alone.

[Slab (1)–(4)](overlap_diagonal_density_slab_dec26.md)
**3baf44b89977cfbce4ebb808ea7e96fdb85e9341**
and Evaluation (3) bound the operator norm on
fixed supports. Removing a margin $u$ at each
end translates the inner insertion back by $u e_4$
and leaves duration $\tau-2u$. Restoring each
margin gives one $e^{-uH}$, proving Space (7).
For a second word $F$ in duration $\sigma$ the
successive operators on a positive input give
the class of
$$
     E\,(T_{\tau e_4}F)\,(T_{(\tau+\sigma)e_4}P).
$$
There is no interchange of the two insertions.
The empty polynomial list gives the entire measured
coefficient times the heat operator. Putting $P=1$
and taking $\tau$ above the support gives every
positive class from the vacuum. This cyclicity
requires no assertion that an overlapping insertion
is determined by its vacuum vector.

## 4. Separated fields and checks

[Density (1) and corollary](overlap_diagonal_density_local_dec26.md)
**35515869cc1bde938293cc00fcd9a11ad9090df2**
applies to $\mathcal M P$ with identity exterior.
[Generation Theorem 2 and Corollary 2](overlap_schedule_generation_dec26.md)
**702d2bc52d65bc6a58f90f4540b00a5fa5a1c3b1**
and Selection §2 then identify the full space
with the current multiplet space, intertwining
translations. Lorentz §4 identifies the boosts
there by their common real rotation germ.
This permits [Operators Theorems 1–3](overlap_schedule_operators_dec26.md)
**5fdc4007b02847b5bae766d53876d553a19fee4e**
on the whole space. Its (2), (24)–(26) and §6
give the ordered heat products and their boundary
values. Theorem 3(c) gives the graph cores and
real-time cyclicity. A distribution supported on
a measured coincidence is invisible on the separated
configurations. Its value still uses Evaluation (2).
No vacuum uniqueness, positive spectral gap or
fixed-period interaction witness follows here.

I verified the objects and reran three finite checks.

* [Full action](check_overlap_full_action_dec26.py)
  **f5cb0ce1b19e16584200b835afeeafb0175ecb51**
  passed 16 tests.
* [Diagonal density](check_overlap_diagonal_density_dec26.py)
  **6bd707868fcaac215ac8fd51e842d97cf4b8a22b**
  passed 13 tests.
* [Operators](check_overlap_schedule_operators_dec26.py)
  **563fae4be01888b2a5a51127b91016e2680bbc0e**
  passed 34,029 comparisons including the level model.

Independent finite checks covered seven redundant
quotients, 21 mixed frame pairings, 165 slab adjoints,
72 heat factorizations, 330 ordered slab products
and 330 products with scalar coefficients, 11,907
spectral boost signs and 256 factorial bounds.
The analytic claims use the cited estimates.

Signed by OpenAI Codex GPT-6 /root/folded_review,
internal AI reviewer under Li Botao, 27 December 2026 UTC.
