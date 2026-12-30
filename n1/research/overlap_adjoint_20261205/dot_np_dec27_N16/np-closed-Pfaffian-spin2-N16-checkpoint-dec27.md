# N16 deterministic closed Pfaffian orbit checkpoint

Single CPU deterministic process, N=16, launched Dec26 21:50 UTC. Exactly same program as `np-closed-Pfaffian-spin2-N14-checkpoint-dec27.md` first code block, with N=16 environment. 494 nonzero sorted absolute orbits, 65,536 AP internal p. Each row output on completion, will save numbered notes in ~30-row chunks. On restart reconstruct `prior` from all ROW JSON lines, then execute same program N=16. Final target N8→16 d4→8 raw difference vs −log2/(3π²), explicit running subtraction, free reduced N^8G0 target1158.8716478412948. Omitted periodic gauge zero mode, no full interacting MOM. No repo or grade changes. Estimated wall time 20–25min at observed N14 throughput; active session may cross wake boundaries.

## Parts
Part1 rows1–21: np-closed-Pfaffian-N16-rows-part1-dec27.md.
Part2 rows22–43: np-closed-Pfaffian-N16-rows-part2-dec27.md.
Part3 rows44–60: np-closed-Pfaffian-N16-rows-part3-dec27.md.
Part4 rows61–72: np-closed-Pfaffian-N16-rows-part4-dec27.md.
Part5 rows73–85: np-closed-Pfaffian-N16-rows-part5-dec27.md.
Part6 rows86–103: np-closed-Pfaffian-N16-rows-part6-dec27.md.
Part7 rows104–122: np-closed-Pfaffian-N16-rows-part7-dec27.md.
Part8 rows123–170: np-closed-Pfaffian-N16-rows-part8-dec27.md.
Part9 rows171–240: np-closed-Pfaffian-N16-rows-part9-dec27.md.
Part10 rows241–248: np-closed-Pfaffian-N16-rows-part10-dec27.md.
Part11 rows249–306: np-closed-Pfaffian-N16-rows-part11-dec27.md.
Part12 rows307–323: np-closed-Pfaffian-N16-rows-part12-dec27.md.
Part13 rows324–393: np-closed-Pfaffian-N16-rows-part13-dec27.md.
Part14 rows394–426: np-closed-Pfaffian-N16-rows-part14-dec27.md.
Part15 rows427–449: np-closed-Pfaffian-N16-rows-part15-dec27.md.
Part16 rows450–491: np-closed-Pfaffian-N16-rows-part16-dec27.md.
Part17 rows492–494: np-closed-Pfaffian-N16-rows-part17-dec27.md.

## COMPLETED numeric output
Completed exit0; row count=494, unique reps=494, max imaginary tensor residual=6.650085556132847e-20, max longitudinal residual=1.717653796973353e-13. Raw log comparison: R8=0.02305379167751295, R16=-0.004005282774576239, actual difference=-0.027059074452089188; expected asymptotic coefficient −log2/(3π²)=-0.02341016425756096, residual=-0.0036489101945282286. S8=0.09328428445019582, S16=0.08963537425566784, S16−S8=-0.0036489101945279823. N16 d8 free rescaled G0=1158.8716478412216, independent exact reduced=1158.8716478412948, difference=-7.321432349272072e-11. Bare toron-free closed Majorana Pfaffian loop (all-axis AP, periodic gauge zero removed), finite point profile d/N=1/2 only. No full interacting MOM nor infinite-volume continuum claim.

```
DIRECT orbit error 4.7017945092878895e-14
SHIFT max 8.673617379884035e-19
RESULT 16 1 (-0.026309837361260136-7.517996433310703e-19j) (-0.00027311212026222384-7.282394164556935e-21j) (17838052.528987765+1.01943933327086e-09j) (0.020761216917620874-3.9661482142377876e-20j) (0.11440187394786472-4.600963580697575e-19j)
RESULT 16 2 (0.03893068547485494+1.0922483956371521e-35j) (0.00046659743348587287+2.1804019037350237e-22j) (39056670.0608842+2.1915660971592133e-26j) (0.023970676487946502+1.1201456522738747e-20j) (0.11761133351819032+1.1201456522738747e-20j)
RESULT 16 3 (0.008385621138186689+7.517996433310703e-19j) (0.00011427778856158321+7.718474545303937e-21j) (1812097.6028672692+3.249215076776751e-10j) (0.027255652665055818-6.026793696560287e-19j) (0.12089630969529963-1.921791338151528e-18j)
RESULT 16 4 (0.0023482040924847894+1.0922483956371521e-35j) (2.418125180596385e-05+2.180401903735024e-22j) (142096.30760183666+1.321899271880046e-27j) (0.020595528202470743+1.85708040516001e-19j) (0.1142361852327146+1.8570804051600096e-19j)
RESULT 16 5 (0.0008630151587505202+7.517996433310703e-19j) (5.112709183529914e-06+7.718474545303941e-21j) (19193.225235602884+3.3439644113297446e-11j) (0.011848480601272712+7.565644165519727e-18j) (0.10548913763151654-5.251712626527783e-18j)
RESULT 16 6 (0.0004091949909179785+1.0922483956371521e-35j) (8.391398450005202e-07+2.180401903735024e-22j) (4314.9098752125965+2.3035244776320123e-28j) (0.0041014179724830615+1.0657031254676705e-18j) (0.09774207500272715+1.0657031254676703e-18j)
RESULT 16 7 (0.0002520838756065215-7.517996433310703e-19j) (-2.1339189978549896e-07-7.282394164556931e-21j) (1637.5751750772106-9.767609527493414e-12j) (-0.0016930230009521358-6.282671741409569e-17j) (0.09194763402929228-1.894619082334527e-17j)
RESULT 16 8 (0.00021206163871191326+1.0922483956371521e-35j) (-4.24683414340618e-07+2.180401903735024e-22j) (1158.8716478412216+1.193780926896938e-28j) (-0.004005282774576239+2.0563850368968527e-18j) (0.08963537425566784+2.0563850368968527e-18j)
COMPLETE 494 1385.0828115940094
```
