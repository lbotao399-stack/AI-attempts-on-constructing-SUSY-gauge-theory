#!/usr/bin/env python3
"""Verify exact archived author source locks and the explicitly scoped audit logs."""
from pathlib import Path
import hashlib,json,re
root=Path(__file__).resolve().parent
lanes=json.loads((root/'AUDIT_LANES.json').read_text())
allowed={'propext','Classical.choice','Quot.sound'}
allnames=set()
for lane in lanes:
    directory=root/lane['lane']
    for fn in ('SHA256SUMS','SOURCE_SHA256SUMS','REPLAY_SHA256SUMS'):
        lock=directory/fn
        if lock.exists():
            for line in lock.read_text().splitlines():
                expected,name=line.split(None,1)
                p=directory/name.lstrip('*')
                assert hashlib.sha256(p.read_bytes()).hexdigest()==expected,p
    s=(root/lane['audit_log']).read_text()
    assert not any(x in s for x in ('sorryAx','error:')),lane
    names=set(re.findall(r"'([^']+)' does not depend on any axioms",s))
    for name,axes in re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",s):
        assert set(map(str.strip,axes.split(',')))<=allowed,(name,axes)
        names.add(name)
    assert len(names)==lane['distinct_standard_or_axiom_free'],lane
    assert not (names&allnames),names&allnames
    allnames|=names
    print(lane['lane'],len(names),'distinct standard or axiom-free')
assert len(allnames)==473
print('PASS: 473 distinct names in exact historical/author audit logs; not a fresh Lean build.')
