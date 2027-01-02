import random,itertools
r=random.Random(413)
N=0
for _ in range(4000):
    keys=list(range(r.randrange(1,7)))
    members={k for k in keys if r.randrange(2)}
    allchoices=list(itertools.product(*[range(r.randrange(1,4))for k in keys]))
    def local(choice):
        return tuple((k,choice[k],(k,choice[k]%2),(k,0))for k in keys if k in members)
    orig_raw={raw for choice in allchoices for k,i,raw,z in local(choice)}
    orig_z={z for choice in allchoices for k,i,raw,z in local(choice)}
    proj={local(choice)for choice in allchoices}
    assert {raw for ls in proj for k,i,raw,z in ls}==orig_raw
    assert {z for ls in proj for k,i,raw,z in ls}==orig_z
    assert len(proj)==len({tuple(choice[k]for k in keys if k in members)for choice in allchoices})
    for ls in proj:
        assert sum(1 for b in allchoices if local(b)==ls)==len({tuple(b[k]for k in keys if k not in members)for b in allchoices})
    N+=len(allchoices)
print(N,'full labelled completion / local projection population cases PASS')
