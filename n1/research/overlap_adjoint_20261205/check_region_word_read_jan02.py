from pathlib import Path
from random import Random
p=Path(__file__).resolve().parent
s=(p/'ActualExplicitRegionalFiniteReadsJan02.lean').read_text()
d=(p/'ActualExplicitTwoPhaseDirectProvenanceJan02.lean').read_text()
assert 'variable (hComparisonRead' not in d
assert 'variable (hPopulation' in d
assert 'actualExplicitComparisonReadJan02' in d
assert 'completeFineRead' in d and 'actualExplicitRegionalRepairReadNonemptyJan02' in d
for k in ['actualRegionSignOlderAnchorReadsJan02','actualRegionGraphOlderAnchorReadsJan02','actualFixedNewestSignReadsJan02','actualFixedOlderSignReadsJan02','actualFixedNewestGraphReadsJan02','actualFixedOlderGraphReadsJan02','actualFixedDressedWordReadsJan02','actualPickedReadMembershipJan02','actualFixedComparisonReadFromWordsJan02']:
    assert k in s
rng=Random(1728)
for _ in range(1800):
    n=rng.randrange(2,30)
    # Nontrivial base automorphism preserving read classes.
    classes=[i//2 for i in range(n)]
    a=list(range(n))
    for i in range(0,n-1,2):
        if rng.choice((True,False)): a[i],a[i+1]=a[i+1],a[i]
    u=list(range(n)); rng.shuffle(u)
    b=list(range(n));rng.shuffle(b)
    c=list(range(n));rng.shuffle(c)
    inv=lambda arr:[arr.index(i) for i in range(n)]
    compose=lambda x,y:[x[y[i]] for i in range(n)]
    v=compose(compose(c,b),inv(u)); dperm=compose(compose(b,a),inv(b))
    assert compose(v,u)==compose(c,b)
    assert compose(b,a)==compose(dperm,b)
    new=[[x,x+100] for x in classes]
    old=[[] for i in range(n)]
    for i in range(n):old[b[i]]=[classes[i]+200,classes[i]+400]
    newchart=[new[inv(u)[i]] for i in range(n)]
    oldchart=[old[inv(c)[i]] for i in range(n)]
    picks=[rng.randrange(n) for _ in range(rng.randrange(1,40))]
    # Preserve exact multiplicity and order of the rotation/delta/ad/tail read word.
    master=[]; physical=[]
    for x in picks:
        master+=new[x]+old[b[x]]
        xx=u[inv(a)[x]]
        physical+=newchart[xx]+oldchart[v[xx]]
    assert master==physical
print('PASS 1800 nontrivial base automorphism, four-corner and ordered read word cases; not native replay')
